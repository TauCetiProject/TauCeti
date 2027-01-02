/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.Centralizer
public import TauCeti.RepresentationTheory.BrauerCharacter.Basis
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RepresentationTheory.BrauerCharacter.Virtual
import TauCeti.RepresentationTheory.CentralCharacter
import TauCeti.RepresentationTheory.CharacterTable.CoefficientAction
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.RootsOfUnity.Transfer

/-!
# Generalized decomposition numbers

Let `G` be a finite group, `k` a field of characteristic `p` with a primitive `m`-th root of unity,
where `m` is divisible by the order of every `p`-regular element of `G`, and `τ` an identification
of the `m`-th roots of unity of `k` with those of a field `L` of characteristic zero (the case of
interest is `L = ℂ`). For an element `u` of `G`, in practice of `p`-power order, let `(σ i)` be a
complete family of pairwise inequivalent irreducible representations over `k` of the centralizer
`C_G(u)`, with Brauer characters `φ i`. The **generalized decomposition numbers** of a class
function `χ` of `G` at `u` are the scalars `d i` with

`χ (u * v) = ∑ i, d i * φ i v` for every `p`-regular `v ∈ C_G(u)`.

They exist and are unique because the `φ i` are a basis of the functions on the `p`-regular classes
of `C_G(u)` (`TauCeti.brauerCharacterBasis`). For the irreducible characters `χ` of `G` and `u`
running over representatives of the classes of elements of `p`-power order, they are the entries of
the matrix of generalized decomposition numbers `d^u_{χφ}` of `G`. Every element of `G` is conjugate
to such a product `u * v`, so they determine `χ`.

At `u = 1` they are the ordinary decomposition numbers, natural numbers. In general they are neither
nonnegative nor rational: they are integral combinations of the roots of unity whose order divides
that of `u`. The reason is that `u` is central in `C_G(u)`, so that it acts by such a root of unity
on every irreducible constituent of the restriction of `χ`, and that ordinary characters are
integral combinations of irreducible Brauer characters on the `p`-regular elements.

## Main definitions

* `TauCeti.generalizedDecompositionNumber`: the generalized decomposition numbers at `u`, as a
  linear function of the class function.

## Main results

* `TauCeti.apply_mul_eq_sum_generalizedDecompositionNumber_mul` and
  `TauCeti.generalizedDecompositionNumber_eq_iff`: the defining expansion and its uniqueness.
* `TauCeti.generalizedDecompositionNumber_map`: compatibility with a change of the field `L`.
* `TauCeti.generalizedDecompositionNumber_mem_of_forall_pow_eq_one_mem` and
  `TauCeti.generalizedDecompositionNumber_mem_adjoin`: **integrality**. The generalized
  decomposition numbers of a virtual character lie in `ℤ[ζ]`, for `ζ` a primitive root of unity of
  order `orderOf u`.
* `TauCeti.generalizedDecompositionNumber_one_eq_decompositionMatrix`: at `u = 1` they are the
  entries of the decomposition matrix.
* `TauCeti.generalizedDecompositionNumber_of_isPGroup`: if `C_G(u)` is a `p`-group, the only
  generalized decomposition number of `χ` at `u` is the value `χ u`.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Definition 1.9, p. 15.
-/

public section

open MonoidAlgebra Module Subgroup

namespace TauCeti

universe u v w

/-! ### The numbers and their characterization -/

section Definition

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
  [CharP k p] {L : Type*} [Field L] [CharZero L] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity k m]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m L) {u : G}
  (hdvd : ∀ c : centralizer {u}, p.Coprime (orderOf c) → orderOf c ∣ m)
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)] (σ : ∀ i, Representation k (centralizer {u}) (V i))
  [∀ i, (σ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
  (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ' : Representation k (centralizer {u}) W), σ'.IsIrreducible →
      ∃ i, Nonempty (σ'.Equiv (σ i)))

/-- **The generalized decomposition numbers** at an element `u` of `G`, with respect to a complete
family `(σ i)` of pairwise inequivalent irreducible representations of `C_G(u)` over `k`: the
coordinates of the function `v ↦ χ (u * v)` on the `p`-regular classes of `C_G(u)` in the basis of
the irreducible Brauer characters of the `σ i`. They depend linearly on the class function `χ`. For
`χ` an irreducible character of `G` and `φ` the Brauer character of `σ i`, the number
`generalizedDecompositionNumber p τ hdvd σ h hcomp χ i` is usually written `d^u_{χφ}`. -/
noncomputable def generalizedDecompositionNumber : ClassFunction L G →ₗ[L] ι →₀ L :=
  (brauerCharacterBasis p τ hdvd σ h hcomp).repr.toLinearMap ∘ₗ
    ClassFunction.restrictPRegular p ∘ₗ ClassFunction.translateCentralizer u

/-- The generalized decomposition numbers at `u` are the coordinates of the translate by `u` in the
basis of irreducible Brauer characters of the centralizer. -/
theorem generalizedDecompositionNumber_def (χ : ClassFunction L G) :
    generalizedDecompositionNumber p τ hdvd σ h hcomp χ =
      (brauerCharacterBasis p τ hdvd σ h hcomp).repr
        (ClassFunction.restrictPRegular p (ClassFunction.translateCentralizer u χ)) := (rfl)

/-- **Uniqueness of the generalized decomposition numbers**: they are the only scalars `d i` with
`χ (u * v) = ∑ i, d i * φ i v` for every `p`-regular `v` in the centralizer of `u`. -/
theorem generalizedDecompositionNumber_eq_iff [Fintype ι] {χ : ClassFunction L G} {d : ι → L} :
    ⇑(generalizedDecompositionNumber p τ hdvd σ h hcomp χ) = d ↔
      ∀ v : centralizer {u}, p.Coprime (orderOf v) →
        χ.val (u * v) = ∑ i, d i * (σ i).brauerCharacter p τ v := by
  simp [generalizedDecompositionNumber_def, brauerCharacterBasis_repr_restrictPRegular_eq_iff]

/-- **The defining expansion**: `χ (u * v) = ∑ i, d i * φ i v` for every `p`-regular element `v` of
the centralizer of `u`, where the `d i` are the generalized decomposition numbers of `χ` at `u` and
`φ i` is the Brauer character of `σ i`. -/
theorem apply_mul_eq_sum_generalizedDecompositionNumber_mul [Fintype ι] (χ : ClassFunction L G)
    {v : centralizer {u}} (hv : p.Coprime (orderOf v)) :
    χ.val (u * v) = ∑ i, generalizedDecompositionNumber p τ hdvd σ h hcomp χ i *
      (σ i).brauerCharacter p τ v :=
  (generalizedDecompositionNumber_eq_iff p τ hdvd σ h hcomp).1 rfl v hv

/-- The generalized decomposition numbers at `u` vanish on a class function that vanishes at the
products of `u` with the `p`-regular elements of its centralizer. -/
theorem generalizedDecompositionNumber_eq_zero {χ : ClassFunction L G}
    (hχ : ∀ v : centralizer {u}, p.Coprime (orderOf v) → χ.val (u * v) = 0) :
    generalizedDecompositionNumber p τ hdvd σ h hcomp χ = 0 := by
  have : ClassFunction.restrictPRegular p (ClassFunction.translateCentralizer u χ) = 0 := by
    rw [← map_zero (ClassFunction.restrictPRegular p), ClassFunction.restrictPRegular_eq_iff]
    simpa using hχ
  rw [generalizedDecompositionNumber_def, this, map_zero]

/-- **Change of the field of values.** Let `f : L →+* L'` be a homomorphism of fields and `τ'` an
isomorphism into the `m`-th roots of unity of `L'` that is `τ` followed by `f`. The generalized
decomposition numbers for `τ'` of the class function `f ∘ χ` are the images under `f` of those of
`χ` for `τ`. -/
theorem generalizedDecompositionNumber_map {L' : Type*} [Field L'] [CharZero L'] (f : L →+* L')
    (τ' : rootsOfUnity m k ≃* rootsOfUnity m L')
    (hτ : ∀ ζ : rootsOfUnity m k, ((τ' ζ : L'ˣ) : L') = f ((τ ζ : Lˣ) : L))
    (χ : ClassFunction L G) (i : ι) :
    generalizedDecompositionNumber p τ' hdvd σ h hcomp (ClassFunction.map f χ) i =
      f (generalizedDecompositionNumber p τ hdvd σ h hcomp χ i) := by
  have := Module.Finite.finite_basis (brauerCharacterBasis p τ hdvd σ h hcomp)
  let := Fintype.ofFinite ι
  refine congrFun ((generalizedDecompositionNumber_eq_iff p τ' hdvd σ h hcomp
    (d := fun i ↦ f (generalizedDecompositionNumber p τ hdvd σ h hcomp χ i))).2 fun v hv ↦ ?_) i
  rw [ClassFunction.map_apply,
    apply_mul_eq_sum_generalizedDecompositionNumber_mul p τ hdvd σ h hcomp χ hv, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, (σ i).brauerCharacter_eq_map p τ f τ' hτ]

/-! ### Integrality -/

/-- The case of `TauCeti.generalizedDecompositionNumber_mem_of_forall_pow_eq_one_mem` where `L` is
algebraically closed. -/
private theorem generalizedDecompositionNumber_mem_of_isAlgClosed [IsAlgClosed L]
    {χ : ClassFunction L G} (hχ : (χ : G → L) ∈ virtualCharacters L G) {A : Subring L}
    (hA : ∀ x : L, x ^ orderOf u = 1 → x ∈ A) (i : ι) :
    generalizedDecompositionNumber p τ hdvd σ h hcomp χ i ∈ A := by
  let z : center (centralizer {u}) := ⟨⟨u, mem_centralizer_singleton_iff.2 (Commute.refl u)⟩,
    mem_center_iff.2 fun c ↦ Subtype.ext (mem_centralizer_singleton_iff.1 c.property).eq⟩
  have hzu : orderOf z = orderOf u := (Subgroup.orderOf_mk _ _).trans (Subgroup.orderOf_mk _ _)
  let : Invertible (Nat.card (centralizer {u}) : L) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  -- Expand the restriction of `χ` to the centralizer in irreducible characters `ψ j`; the central
  -- element `u` acts on the representation affording `ψ j` by its central character, whose value
  -- `c j` is a root of unity.
  obtain ⟨n, hn⟩ := mem_virtualCharacters_iff.1
    (comp_mem_virtualCharacters (centralizer {u}).subtype hχ)
  let c (j) := (irreducibleRepresentation L (G := centralizer {u}) j)
    |>.centralCharacterOfBijectiveAlgebraMap
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed z
  have hc (j) : (c j : L) ^ orderOf u = 1 := by
    rw [← hzu, ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  let ψ (j) := ClassFunction.ofCharacter (irreducibleRepresentation L (G := centralizer {u}) j)
  have hsum : ClassFunction.translateCentralizer u χ = ∑ j, ((n j : L) * (c j : L)) • ψ j := by
    ext g
    have hg := congrFun hn (z * g)
    simp only [Finset.sum_apply, Pi.smul_apply, ← character_irreducibleRepresentation,
      Representation.character_mul_eq_centralCharacterOfBijectiveAlgebraMap_mul
        Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed] at hg
    simpa [ψ, c, z, mul_assoc] using hg
  rw [generalizedDecompositionNumber_def, hsum]
  simp only [map_sum, map_smul, sum_apply, _root_.smul_apply]
  refine sum_mem fun j _ ↦ ?_
  obtain ⟨a, ha⟩ := exists_int_brauerCharacterBasis_repr_eq p τ hdvd σ h hcomp (ψ j)
    (by simp [ψ]) i
  rw [ha]
  exact mul_mem (mul_mem (intCast_mem A _) (hA _ (hc j))) (intCast_mem A a)

/-- **Integrality of the generalized decomposition numbers.** Let `L` contain a primitive root of
unity of order the order of `u`. The generalized decomposition numbers at `u` of a virtual character
of `G` over `L` lie in every subring of `L` that contains the roots of unity of order dividing the
order of `u`. -/
theorem generalizedDecompositionNumber_mem_of_forall_pow_eq_one_mem
    [HasEnoughRootsOfUnity L (orderOf u)] {χ : ClassFunction L G}
    (hχ : (χ : G → L) ∈ virtualCharacters L G) {A : Subring L}
    (hA : ∀ x : L, x ^ orderOf u = 1 → x ∈ A) (i : ι) :
    generalizedDecompositionNumber p τ hdvd σ h hcomp χ i ∈ A := by
  -- Extend `τ` to an algebraic closure of `L`.
  let f := algebraMap L (AlgebraicClosure L)
  obtain ⟨τ', hτ'⟩ := exists_rootsOfUnity_mulEquiv_eq_map τ f.injective
  have hχ' : (ClassFunction.map f χ : G → AlgebraicClosure L) ∈
      virtualCharacters (AlgebraicClosure L) G := by
    convert f.comp_mem_virtualCharacters hχ using 1
    ext g
    rw [ClassFunction.map_apply, Function.comp_apply]
  -- The roots of unity of order dividing that of `u` in the closure already lie in `L`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (orderOf u)
  have : NeZero (orderOf u) := ⟨(orderOf_pos u).ne'⟩
  have hmem := generalizedDecompositionNumber_mem_of_isAlgClosed p τ' hdvd σ h hcomp hχ'
    (A := A.map f) (fun x hx ↦ by
      obtain ⟨j, -, rfl⟩ := (hζ.map_of_injective f.injective).eq_pow_of_pow_eq_one hx
      rw [← map_pow]
      exact Subring.mem_map.2
        ⟨_, hA _ (by rw [pow_right_comm, hζ.pow_eq_one, one_pow]), rfl⟩) i
  rw [generalizedDecompositionNumber_map p τ hdvd σ h hcomp f τ' hτ', Subring.mem_map] at hmem
  obtain ⟨a, ha, hfa⟩ := hmem
  exact f.injective hfa ▸ ha

/-- **The generalized decomposition numbers lie in `ℤ[ζ]`**, for `ζ` a primitive root of unity whose
order is the order of `u`, for instance `exp (2πi / |u|)` in `ℂ`. -/
theorem generalizedDecompositionNumber_mem_adjoin {χ : ClassFunction L G}
    (hχ : (χ : G → L) ∈ virtualCharacters L G) {ζ : L} (hζ : IsPrimitiveRoot ζ (orderOf u))
    (i : ι) : generalizedDecompositionNumber p τ hdvd σ h hcomp χ i ∈ Algebra.adjoin ℤ {ζ} := by
  have : NeZero (orderOf u) := ⟨(orderOf_pos u).ne'⟩
  have : HasEnoughRootsOfUnity L (orderOf u) := ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic L _⟩
  refine generalizedDecompositionNumber_mem_of_forall_pow_eq_one_mem p τ hdvd σ h hcomp hχ
    (A := (Algebra.adjoin ℤ {ζ}).toSubring) (fun x hx ↦ ?_) i
  obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) j

/-! ### Centralizers that are `p`-groups -/

/-- **Centralizers that are `p`-groups.** If the centralizer of `u` is a `p`-group, its only
irreducible Brauer character is the trivial one, and the generalized decomposition number of `χ` at
`u` is the value `χ u`. -/
theorem generalizedDecompositionNumber_of_isPGroup (hC : IsPGroup p (centralizer {u}))
    (χ : ClassFunction L G) (i : ι) :
    generalizedDecompositionNumber p τ hdvd σ h hcomp χ i = χ.val u := by
  have he (j : ι) : Nonempty ((σ j).Equiv (Representation.trivial k (centralizer {u}) k)) := by
    have : IsSimpleModule (MonoidAlgebra k (centralizer {u})) (σ j).asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule _).1 inferInstance
    exact Representation.nonempty_equiv_iff.2 (nonempty_linearEquiv_trivial_of_isPGroup p hC _)
  have : Subsingleton ι := ⟨fun j j' ↦ by_contra fun hj ↦
    (h hj).elim ((he j).some.trans (he j').some.symm)⟩
  let := Fintype.ofFinite ι
  have hone : finrank k (V i) = 1 := by simpa using (he i).some.toLinearEquiv.finrank_eq
  have hval := apply_mul_eq_sum_generalizedDecompositionNumber_mul p τ hdvd σ h hcomp χ (v := 1)
    (by simp)
  rw [Fintype.sum_subsingleton _ i, Representation.brauerCharacter_one, hone] at hval
  simpa using hval.symm

end Definition

/-! ### The case `u = 1` -/

section One

variable {O : Type u} [CommRing O] [IsDomain O] [IsLocalRing O] {G : Type v} [Group G] [Finite G]
  {κ : Type*} {M : κ → Type v} [∀ c, AddCommGroup (M c)] [∀ c, Module O (M c)]
  [∀ c, Module.Finite O (M c)] [∀ c, Module.Free O (M c)] (ρ : ∀ c, Representation O G (M c))
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p] {L : Type*} [Field L] [CharZero L]
  {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity O m]
  [HasEnoughRootsOfUnity (IsLocalRing.ResidueField O) m]
  (τ : rootsOfUnity m (IsLocalRing.ResidueField O) ≃* rootsOfUnity m L)
  (hdvd : ∀ c : centralizer {(1 : G)}, p.Coprime (orderOf c) → orderOf c ∣ m)
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (IsLocalRing.ResidueField O) (V i)]
  [∀ i, FiniteDimensional (IsLocalRing.ResidueField O) (V i)]
  (σ : ∀ i, Representation (IsLocalRing.ResidueField O) (centralizer {(1 : G)}) (V i))
  [∀ i, (σ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
  (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module (IsLocalRing.ResidueField O) W]
    [FiniteDimensional (IsLocalRing.ResidueField O) W]
    (σ' : Representation (IsLocalRing.ResidueField O) (centralizer {(1 : G)}) W),
      σ'.IsIrreducible → ∃ i, Nonempty (σ'.Equiv (σ i)))

/-- **At `u = 1` the generalized decomposition numbers are the decomposition numbers.** Let `O` be a
local domain containing a primitive `m`-th root of unity, with residue field `k` of characteristic
`p`, and `f : O →+* L` a ring homomorphism compatible with the identification `τ` of the `m`-th
roots of unity of `k` with those of `L`. If `χ` is the character of the lattice `ρ c`, read in `L`
through `f`, then its generalized decomposition numbers at `1` are the Jordan–Hölder multiplicities
of the `σ i` in the reduction of `ρ c`, where the irreducible representations `σ i` of the
centralizer of `1` are read as representations of `G`. -/
theorem generalizedDecompositionNumber_one_eq_decompositionMatrix (f : O →+* L)
    (hf : ∀ x : O, x ^ m = 1 →
      rootsOfUnityLift τ (algebraMap O (IsLocalRing.ResidueField O) x) = f x)
    {χ : ClassFunction L G} {c : κ} (hχ : ∀ g, χ.val g = f (LinearMap.trace O (M c) (ρ c g)))
    (i : ι) :
    generalizedDecompositionNumber p τ hdvd σ h hcomp χ i =
      decompositionMatrix ρ (fun i ↦ Representation.asModule
        ((σ i).comp (centralizerSingletonOneEquiv (G := G)).toMonoidHom)) c i := by
  have := Module.Finite.finite_basis (brauerCharacterBasis p τ hdvd σ h hcomp)
  let := Fintype.ofFinite ι
  let e := centralizerSingletonOneEquiv (G := G)
  let σ' (i : ι) : Representation (IsLocalRing.ResidueField O) G (V i) := (σ i).comp e.toMonoidHom
  have (i : ι) : (σ' i).IsIrreducible :=
    (e.toMonoidHom.isIrreducible_comp_surjective_iff e.surjective (σ i)).2 inferInstance
  refine congrFun ((generalizedDecompositionNumber_eq_iff p τ hdvd σ h hcomp (χ := χ)
    (d := fun i ↦ (decompositionMatrix ρ (fun i ↦ (σ' i).asModule) c i : L))).2 fun v hv ↦ ?_) i
  have hv' : p.Coprime (orderOf (v : G)) := by rwa [Subgroup.orderOf_coe]
  rw [one_mul, hχ, character_eq_sum_decompositionMatrix_mul ρ σ' p τ
    ((Representation.pairwise_isEmpty_equiv_comp_iff_of_surjective _ e.surjective).2 h)
    (fun W ↦ (e.forall_isIrreducible_exists_equiv_comp_iff σ).2 (hcomp W)) f hf hv'
    (by rw [Subgroup.orderOf_coe]; exact hdvd v hv) c]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  have hev : e.toMonoidHom (v : G) = v := Subtype.ext (coe_centralizerSingletonOneEquiv (v : G))
  rw [Representation.brauerCharacter_comp_of_injective p τ (σ i) e.toMonoidHom e.injective, hev]

end One

end TauCeti
