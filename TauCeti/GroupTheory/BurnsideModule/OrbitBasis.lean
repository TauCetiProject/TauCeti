/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType
public import TauCeti.GroupTheory.BurnsideModule.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Sigma

/-!
# The orbit basis of the Burnside module

A transitive right-free biset with finitely many right orbits is the coset space
`(G × H) ⧸ φ.partialGraph` of the graph of a homomorphism `φ : K →* H`, for a subgroup `K` of finite
index in `G`. Equivalently it is the balanced product `G ×_K H`. It determines `φ` up to conjugation
in `G` and `H`. Decomposing bisets into orbits shows that the classes of these transitive bisets
form a basis of the Burnside module `A(G, H)`, and that a biset can be recovered up to isomorphism
from its class.

## Main definitions and results

* `TauCeti.BurnsideModule.OrbitIndex G H`: the index set, conjugacy classes of homomorphisms
  `φ : K →* H` with `K` of finite index in `G`. Equality of two indices is described by
  `TauCeti.BurnsideModule.OrbitIndex.mk_eq_mk_iff`.
* `TauCeti.BurnsideModule.orbitBasis`: the basis of `A(G, H)` over `ℤ`. Its elements are computed by
  `TauCeti.BurnsideModule.orbitBasis_mk`, and the coordinates of a biset, which count its orbits of
  each type, by `TauCeti.BurnsideModule.orbitBasis_repr_mk`.
* `TauCeti.BurnsideModule.mk_eq_mk_iff`: two bisets have the same class exactly when they are
  isomorphic.

## References

* W. Dwyer, E. Friedlander and S. Mitchell, *The generalized Burnside ring and the
  K-theory of a ring with roots of unity*, K-Theory 6 (1992), §2.
-/

public section

open MulAction
open scoped Pointwise

namespace TauCeti

namespace BurnsideModule

variable (G H : Type*) [Group G] [Group H]

/-- The index set of the orbit basis of `A(G, H)`: homomorphisms to `H` from subgroups of finite
index in `G`, up to conjugation in `G` and `H`. It is realized by the conjugacy classes of their
graphs in `G × H`. -/
def OrbitIndex : Type _ :=
  {c : orbitRel.Quotient (ConjAct (G × H)) (Subgroup (G × H)) //
    ∃ (K : Subgroup G) (φ : K →* H), K.FiniteIndex ∧ Quotient.mk _ φ.partialGraph = c}

namespace OrbitIndex

variable {G H} {K L : Subgroup G}

/-- The class of a homomorphism defined on a subgroup of finite index. -/
noncomputable def mk (φ : K →* H) [hK : K.FiniteIndex] : OrbitIndex G H :=
  ⟨Quotient.mk _ φ.partialGraph, K, φ, hK, rfl⟩

/-- Every index is the class of a homomorphism. -/
@[elab_as_elim]
theorem ind {p : OrbitIndex G H → Prop}
    (h : ∀ (K : Subgroup G) (φ : K →* H) [K.FiniteIndex], p (mk φ)) (c : OrbitIndex G H) : p c := by
  obtain ⟨_, K, φ, hK, rfl⟩ := c
  exact h K φ

/-- Two homomorphisms have the same index exactly when their transitive bisets are isomorphic. -/
theorem mk_eq_mk_iff_exists_equiv {φ : K →* H} {ψ : L →* H} [K.FiniteIndex] [L.FiniteIndex] :
    mk φ = mk ψ ↔ ∃ e : (G × H) ⧸ φ.partialGraph ≃ (G × H) ⧸ ψ.partialGraph,
      ∀ (a : G × H) x, e (a • x) = a • e x := by
  rw [Subgroup.exists_equiv_quotient_iff_mem_orbit, ← orbitRel_apply]
  exact Subtype.ext_iff.trans Quotient.eq

/-- Two homomorphisms have the same index exactly when they are conjugate: an element of `G`
conjugates one domain onto the other, and the homomorphisms then agree up to conjugation in `H`. -/
theorem mk_eq_mk_iff {φ : K →* H} {ψ : L →* H} [K.FiniteIndex] [L.FiniteIndex] :
    mk φ = mk ψ ↔ ∃ (g : G) (h : H) (hg : ∀ x : G, g * x * g⁻¹ ∈ K ↔ x ∈ L),
      ∀ x : L, φ ⟨g * x.val * g⁻¹, (hg _).mpr x.property⟩ = h * ψ x * h⁻¹ :=
  mk_eq_mk_iff_exists_equiv.trans (φ.exists_equiv_quotient_partialGraph_iff ψ)

section ofOrbit

variable {X Y : Type*} [MulAction (G × H) X] [IsFiniteRightFreeBiset G H X]
  [MulAction (G × H) Y] [IsFiniteRightFreeBiset G H Y]

/-- The index of an orbit of a biset. It records the conjugacy class of the stabilizers of the
points of the orbit. -/
noncomputable def ofOrbit (ω : orbitRel.Quotient (G × H) X) : OrbitIndex G H :=
  ⟨ω.orbitType, by
    induction ω using Quotient.inductionOn with
    | h x =>
      obtain ⟨K, φ, hK, hφ⟩ := IsFiniteRightFreeBiset.exists_stabilizer_eq_partialGraph (G := G)
        (H := H) x
      exact ⟨K, φ, hK, by rw [orbitRel.Quotient.orbitType_mk, hφ]⟩⟩

/-- Two orbits have the same index exactly when they have the same orbit type. -/
theorem ofOrbit_eq_ofOrbit_iff {ω : orbitRel.Quotient (G × H) X}
    {η : orbitRel.Quotient (G × H) Y} : ofOrbit ω = ofOrbit η ↔ ω.orbitType = η.orbitType :=
  Subtype.ext_iff

/-- The orbit of a point whose stabilizer is the graph of `φ` has the index of `φ`. -/
theorem ofOrbit_mk_eq {φ : K →* H} [K.FiniteIndex] {x : X}
    (hx : stabilizer (G × H) x = φ.partialGraph) :
    ofOrbit (Quotient.mk _ x : orbitRel.Quotient (G × H) X) = mk φ :=
  Subtype.ext ((orbitRel.Quotient.orbitType_mk x).trans (congrArg _ hx))

/-- Injective equivariant maps preserve the index of an orbit. -/
@[simp]
theorem ofOrbit_orbitRelQuotientMap (f : X →[G × H] Y) (hf : Function.Injective f)
    (ω : orbitRel.Quotient (G × H) X) : ofOrbit (f.orbitRelQuotientMap ω) = ofOrbit ω :=
  ofOrbit_eq_ofOrbit_iff.mpr (orbitRel.Quotient.orbitType_orbitRelQuotientMap f hf ω)

end ofOrbit

end OrbitIndex

attribute [local instance] IsFiniteRightFreeBiset.finite_orbitRelQuotient

variable {G H}

/-- The class of the transitive biset with a given index. -/
private noncomputable def orbitClass (c : OrbitIndex G H) : BurnsideModule G H :=
  have := c.property.choose_spec.choose_spec.1
  BurnsideModule.mk G H ((G × H) ⧸ c.property.choose_spec.choose.partialGraph)

private theorem orbitClass_mk {K : Subgroup G} (φ : K →* H) [K.FiniteIndex] :
    orbitClass (OrbitIndex.mk φ) = BurnsideModule.mk G H ((G × H) ⧸ φ.partialGraph) := by
  have h := (OrbitIndex.mk φ).property.choose_spec.choose_spec
  have := h.1
  obtain ⟨e, he⟩ := OrbitIndex.mk_eq_mk_iff_exists_equiv.mp (Subtype.ext h.2 :
    OrbitIndex.mk (OrbitIndex.mk φ).property.choose_spec.choose = OrbitIndex.mk φ)
  exact mk_congr e he

private theorem mk_quotient_eq_orbitClass {K : Subgroup G} (φ : K →* H) [K.FiniteIndex]
    {S : Subgroup (G × H)} (hS : S = φ.partialGraph) [IsFiniteRightFreeBiset G H ((G × H) ⧸ S)] :
    BurnsideModule.mk G H ((G × H) ⧸ S) = orbitClass (OrbitIndex.mk φ) := by
  subst hS
  exact (orbitClass_mk φ).symm

/-- A biset is the disjoint union of its orbits. -/
private theorem mk_eq_sum_orbitClass (X : Type*) [MulAction (G × H) X]
    [IsFiniteRightFreeBiset G H X] [Fintype (orbitRel.Quotient (G × H) X)] :
    BurnsideModule.mk G H X =
      ∑ ω : orbitRel.Quotient (G × H) X, orbitClass (OrbitIndex.ofOrbit ω) := by
  have hx : Function.Bijective fun ω : orbitRel.Quotient (G × H) X ↦
      (Quotient.mk'' ω.out : orbitRel.Quotient (G × H) X) :=
    Function.bijective_iff_has_inverse.mpr ⟨id, Quotient.out_eq', Quotient.out_eq'⟩
  choose K φ hK hφ using fun ω : orbitRel.Quotient (G × H) X ↦
    IsFiniteRightFreeBiset.exists_stabilizer_eq_partialGraph (G := G) (H := H) ω.out
  have hS (ω : orbitRel.Quotient (G × H) X) :
      IsFiniteRightFreeBiset G H ((G × H) ⧸ stabilizer (G × H) ω.out) := hφ ω ▸ inferInstance
  rw [← mk_congr (MulAction.sigmaQuotientStabilizerEquiv (G × H) hx)
    (MulAction.sigmaQuotientStabilizerEquiv_smul (G × H) hx), mk_sigma]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [mk_quotient_eq_orbitClass (φ ω) (hφ ω), ← OrbitIndex.ofOrbit_mk_eq (hφ ω), ω.out_eq]

/-- The formal sum of the indices of the orbits of a biset. -/
private noncomputable def orbitSum (X : Type*) [MulAction (G × H) X]
    [IsFiniteRightFreeBiset G H X] : OrbitIndex G H →₀ ℤ :=
  letI := Fintype.ofFinite (orbitRel.Quotient (G × H) X)
  ∑ ω : orbitRel.Quotient (G × H) X, Finsupp.single (OrbitIndex.ofOrbit ω) 1

private theorem orbitSum_eq (X : Type*) [MulAction (G × H) X] [IsFiniteRightFreeBiset G H X]
    [Fintype (orbitRel.Quotient (G × H) X)] : orbitSum X =
      ∑ ω : orbitRel.Quotient (G × H) X, Finsupp.single (OrbitIndex.ofOrbit ω) 1 := by
  rw [orbitSum]
  congr!

private theorem orbitSum_congr {X Y : Type*} [MulAction (G × H) X] [MulAction (G × H) Y]
    [IsFiniteRightFreeBiset G H X] [IsFiniteRightFreeBiset G H Y] (e : X ≃ Y)
    (he : ∀ (a : G × H) x, e (a • x) = a • e x) : orbitSum (G := G) (H := H) X = orbitSum Y := by
  let := Fintype.ofFinite (orbitRel.Quotient (G × H) X)
  let := Fintype.ofFinite (orbitRel.Quotient (G × H) Y)
  let f : X →[G × H] Y := ⟨e, he⟩
  rw [orbitSum_eq, orbitSum_eq]
  exact Fintype.sum_bijective f.orbitRelQuotientMap
    ⟨f.orbitRelQuotientMap_injective e.injective Function.surjective_id,
      f.orbitRelQuotientMap_surjective e.surjective⟩ _ _
    fun ω ↦ by rw [OrbitIndex.ofOrbit_orbitRelQuotientMap f e.injective]

private theorem orbitSum_sum (X Y : Type*) [MulAction (G × H) X] [MulAction (G × H) Y]
    [IsFiniteRightFreeBiset G H X] [IsFiniteRightFreeBiset G H Y] :
    orbitSum (G := G) (H := H) (X ⊕ Y) = orbitSum X + orbitSum Y := by
  let := Fintype.ofFinite (orbitRel.Quotient (G × H) X)
  let := Fintype.ofFinite (orbitRel.Quotient (G × H) Y)
  let := Fintype.ofFinite (orbitRel.Quotient (G × H) (X ⊕ Y))
  rw [orbitSum_eq, orbitSum_eq, orbitSum_eq, ← MulAction.orbitRelQuotientSumEquiv.symm.sum_comp,
    Fintype.sum_sum_type]
  let i : X →[G × H] X ⊕ Y := ⟨.inl, fun _ _ ↦ rfl⟩
  let j : Y →[G × H] X ⊕ Y := ⟨.inr, fun _ _ ↦ rfl⟩
  have hi (ω : orbitRel.Quotient (G × H) X) :
      MulAction.orbitRelQuotientSumEquiv.symm (.inl ω) = i.orbitRelQuotientMap ω := by
    induction ω using Quotient.inductionOn with
    | h x =>
      exact (MulAction.orbitRelQuotientSumEquiv_symm_inl_mk x).trans
        (i.orbitRelQuotientMap_mk x).symm
  have hj (ω : orbitRel.Quotient (G × H) Y) :
      MulAction.orbitRelQuotientSumEquiv.symm (.inr ω) = j.orbitRelQuotientMap ω := by
    induction ω using Quotient.inductionOn with
    | h y =>
      exact (MulAction.orbitRelQuotientSumEquiv_symm_inr_mk y).trans
        (j.orbitRelQuotientMap_mk y).symm
  simp only [hi, hj, OrbitIndex.ofOrbit_orbitRelQuotientMap i Sum.inl_injective,
    OrbitIndex.ofOrbit_orbitRelQuotientMap j Sum.inr_injective]

private theorem orbitSum_quotient {K : Subgroup G} (φ : K →* H) [K.FiniteIndex] :
    orbitSum ((G × H) ⧸ φ.partialGraph) = Finsupp.single (OrbitIndex.mk φ) 1 := by
  let : Unique (orbitRel.Quotient (G × H) ((G × H) ⧸ φ.partialGraph)) :=
    { default := Quotient.mk _ (QuotientGroup.mk 1), uniq := fun _ ↦ Subsingleton.elim _ _ }
  rw [orbitSum_eq, Fintype.sum_unique]
  exact congrArg (Finsupp.single · 1) (OrbitIndex.ofOrbit_mk_eq (stabilizer_quotient _))

variable (G H) in
/-- The homomorphism recording how many orbits of each index a biset has. -/
private noncomputable def orbitHom : BurnsideModule G H →+ (OrbitIndex G H →₀ ℤ) :=
  lift (fun X _ _ ↦ orbitSum X) (fun _ _ _ _ _ _ e he ↦ orbitSum_congr e he)
    fun X Y _ _ _ _ ↦ orbitSum_sum X Y

variable (G H) in
/-- The homomorphism sending an index to the class of the transitive biset. -/
private noncomputable def orbitClassHom : (OrbitIndex G H →₀ ℤ) →+ BurnsideModule G H :=
  Finsupp.liftAddHom fun c ↦ zmultiplesHom _ (orbitClass c)

private theorem orbitClassHom_single (c : OrbitIndex G H) :
    orbitClassHom G H (Finsupp.single c 1) = orbitClass c := by
  rw [orbitClassHom, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]

private theorem orbitHom_orbitClass (c : OrbitIndex G H) :
    orbitHom G H (orbitClass c) = Finsupp.single c 1 := by
  induction c using OrbitIndex.ind with
  | h K φ =>
    obtain ⟨Y, _, _, e, he⟩ :=
      exists_equiv_type (G := G) (H := H) ((G × H) ⧸ φ.partialGraph)
    rw [orbitClass_mk, mk_congr e he, orbitHom, lift_mk, ← orbitSum_congr e he,
      orbitSum_quotient]

variable (G H) in
/-- **The orbit basis.** The Burnside module `A(G, H)` is free, with basis the classes of the
transitive bisets `(G × H) ⧸ φ.partialGraph`, one for each conjugacy class of homomorphisms
`φ : K →* H` on subgroups `K` of finite index in `G`. -/
noncomputable def orbitBasis : Module.Basis (OrbitIndex G H) ℤ (BurnsideModule G H) :=
  .ofRepr <| AddEquiv.toIntLinearEquiv <|
    AddMonoidHom.toAddEquiv (orbitHom G H) (orbitClassHom G H)
      (hom_ext fun X _ _ ↦ by
        let := Fintype.ofFinite (orbitRel.Quotient (G × H) X)
        rw [AddMonoidHom.comp_apply, orbitHom, lift_mk, orbitSum_eq, map_sum,
          AddMonoidHom.id_apply, mk_eq_sum_orbitClass]
        exact Finset.sum_congr rfl fun ω _ ↦ orbitClassHom_single _)
      (Finsupp.addHom_ext' fun c ↦ AddMonoidHom.ext_int <| by
        simp [orbitClassHom_single, orbitHom_orbitClass])

private theorem orbitBasis_eq_orbitClass (c : OrbitIndex G H) :
    orbitBasis G H c = orbitClass c := by
  rw [← orbitClassHom_single]
  -- By definition `orbitBasis` inverts `orbitHom` by `orbitClassHom`.
  rfl

/-- The basis element of `φ : K →* H` is the class of the biset `(G × H) ⧸ φ.partialGraph`, which
is isomorphic to the balanced product `G ×_K H` by
`MonoidHom.bisetProductEquivQuotientPartialGraph`. -/
@[simp]
theorem orbitBasis_mk {K : Subgroup G} (φ : K →* H) [K.FiniteIndex] :
    orbitBasis G H (.mk φ) = BurnsideModule.mk G H ((G × H) ⧸ φ.partialGraph) := by
  rw [orbitBasis_eq_orbitClass, orbitClass_mk]

/-- The class of a biset is the sum of the basis elements of its orbits. -/
theorem mk_eq_sum_orbitBasis (X : Type*) [MulAction (G × H) X] [IsFiniteRightFreeBiset G H X]
    [Fintype (orbitRel.Quotient (G × H) X)] :
    BurnsideModule.mk G H X =
      ∑ ω : orbitRel.Quotient (G × H) X, orbitBasis G H (OrbitIndex.ofOrbit ω) := by
  simp only [orbitBasis_eq_orbitClass, mk_eq_sum_orbitClass]

/-- The coordinate of a biset at an index is the number of its orbits with that index. -/
theorem orbitBasis_repr_mk (X : Type*) [MulAction (G × H) X] [IsFiniteRightFreeBiset G H X]
    (c : OrbitIndex G H) : (orbitBasis G H).repr (BurnsideModule.mk G H X) c =
      Nat.card {ω : orbitRel.Quotient (G × H) X // OrbitIndex.ofOrbit ω = c} := by
  classical
  let := Fintype.ofFinite (orbitRel.Quotient (G × H) X)
  rw [mk_eq_sum_orbitBasis, map_sum, sum_apply]
  simp [Finsupp.single_apply, Fintype.card_subtype, eq_comm]

/-- **Cancellation.** Two bisets have the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {X Y : Type*} [MulAction (G × H) X] [IsFiniteRightFreeBiset G H X]
    [MulAction (G × H) Y] [IsFiniteRightFreeBiset G H Y] :
    BurnsideModule.mk G H X = BurnsideModule.mk G H Y ↔
      ∃ e : X ≃ Y, ∀ (a : G × H) x, e (a • x) = a • e x := by
  refine ⟨fun h ↦ orbitRel.Quotient.exists_equiv_iff_exists_orbitType_eq.mpr ?_,
    fun ⟨e, he⟩ ↦ mk_congr e he⟩
  have hc (c : OrbitIndex G H) :
      Nonempty ({ω : orbitRel.Quotient (G × H) X // OrbitIndex.ofOrbit ω = c} ≃
        {ω : orbitRel.Quotient (G × H) Y // OrbitIndex.ofOrbit ω = c}) := by
    rw [← Finite.card_eq, ← Nat.cast_inj (R := ℤ), ← orbitBasis_repr_mk, h, orbitBasis_repr_mk]
  exact ⟨.ofFiberEquiv fun c ↦ (hc c).some, fun ω ↦
    OrbitIndex.ofOrbit_eq_ofOrbit_iff.mp (Equiv.ofFiberEquiv_map _ ω)⟩

end BurnsideModule

end TauCeti
