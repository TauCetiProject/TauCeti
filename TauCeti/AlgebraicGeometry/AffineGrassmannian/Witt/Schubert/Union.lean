/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Schubert.Bound

import TauCeti.RingTheory.AffineGrassmannian.Lattice.RelativePosition
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Unions of Schubert bounds in the Witt vector affine Grassmannian

Let `p` be a prime. For a set `S` of families `μ : Fin n → ℕ` this file defines the union `Gr_S` of
the Schubert bounds `Gr_{≤μ}` with `μ ∈ S`, a subfunctor of the functor of Witt vector lattices on
perfect rings with `p = 0` (`TauCeti.AffineGrassmannian.schubertUnionWittLatticeSubfunctor`). Its
points over `A` are the lattices whose quotient type at every perfect field over `A` is at most
some member of `S`, which may depend on the field. For `S = {μ}` this is `Gr_{≤μ}`.

The member of `S` has to depend on the field. For a perfect field `K` consider the lattice
`W(K) × p W(K)` over `K × K`, for `n = 1`. It has type `0` at one point of `Spec (K × K)` and type
`1` at the other, so it lies in `Gr_S` for `S = {0, 1}`, but in neither of `Gr_{≤0}` and `Gr_{≤1}`.
Thus `Gr_S` is in general larger than the supremum of the `Gr_{≤μ}` in the lattice of subfunctors,
whose points over `A` are the lattices in some `Gr_{≤μ}(A)`. Over a perfect field the two agree.

The main result is that `Gr_S` is closed for every set `S`, finite or not. Each `Gr_{≤μ}` is closed,
and only finitely many `μ` bound the type of a given lattice over `A` at some perfect field.
Consequently membership in `Gr_S` can be tested on every jointly injective family of maps `A → B k`.

An important case is the boundary of `Gr_{≤μ}`, the locus where the type is not equal to `μ`. It is
`Gr_S` for the set `S` of all `ν` strictly below `μ` in the dominance order, and hence closed. In
the proof by Bhatt and Scholze that `Gr_{≤μ}` is the perfection of a projective scheme, which is an
induction on `μ`, the boundary is the part to which the induction hypothesis applies.

## Main definitions

* `TauCeti.AffineGrassmannian.schubertUnionWittLatticeSubfunctor p n S`: the union `Gr_S`.

## Main results

* `TauCeti.AffineGrassmannian.hasQuotientTypeLE_awayNatCastBaseChange_map_iff`: a lattice over a
  perfect field has quotient type at most `μ` exactly when its base change to a larger perfect field
  does.
* `TauCeti.AffineGrassmannian.mem_schubertUnionWittLatticeSubfunctor_singleton_iff`: for `S = {μ}`,
  the union is `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.mem_schubertUnionWittLatticeSubfunctor_iff_exists_hasQuotientTypeLE`:
  the points of `Gr_S` over a perfect field.
* `TauCeti.AffineGrassmannian.schubertUnionWittLatticeSubfunctor_le`: `Gr_S ⊆ Gr_T` if every member
  of `S` is at most a member of `T` in the dominance order.
* `TauCeti.AffineGrassmannian.finite_setOf_hasQuotientTypeLE_awayNatCastBaseChange`: only finitely
  many `μ` bound the type of a given lattice at some perfect field.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_schubertUnionWittLatticeSubfunctor_iff`: `Gr_S`
  is closed.
* `TauCeti.AffineGrassmannian.forall_map_mem_schubertUnionWittLatticeSubfunctor_iff`: membership in
  `Gr_S` is tested on jointly injective families of maps.
* `TauCeti.AffineGrassmannian.mem_schubertUnionWittLatticeSubfunctor_boundary_iff`,
  `TauCeti.AffineGrassmannian.mem_schubertUnionWittLatticeSubfunctor_boundary_iff_notMem`: the union
  of the `Gr_{≤ν}` for `ν` strictly below `μ` is the boundary of `Gr_{≤μ}`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8, in particular the proof of Theorem 8.3.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u v

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ### Quotient types at perfect fields -/

section QuotientType

variable {ι : Type*} [Fintype ι]

/-- **The bound on the quotient type is invariant under extensions of perfect fields.** For a map
`φ : K → K'` of perfect fields of characteristic `p`, a `W(K)`-lattice has quotient type at most `μ`
exactly when its base change to `W(K')` does. -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_map_iff {K K' : Type*} [Field K] [CharP K p]
    [PerfectRing K p] [Field K'] [CharP K' p] [PerfectRing K' p] (φ : K →+* K') {μ : ι → ℕ}
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (ι → Localization.Away (p : 𝕎 K))} :
    (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔
      Λ.HasQuotientTypeLE μ := by
  classical
  let := (WittVector.map (p := p) φ).toAlgebra
  let := (Localization.awayNatCastMap p (WittVector.map (p := p) φ)).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap p (WittVector.map (p := p) φ)
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast p
    (WittVector.map (p := p) φ)
  have hK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  have hK' := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K')) (p : 𝕎 K')
  -- Both sides are bounds on the relative position to the standard lattice.
  rw [← hasRelativePositionLE_standard_natCast_iff (hξ := hK') (WittVector.irreducible p),
    ← hasRelativePositionLE_standard_natCast_iff (hξ := hK) (WittVector.irreducible p),
    ← awayNatCastBaseChange_standard (WittVector.map φ),
    awayNatCastBaseChange_eq_baseChange, awayNatCastBaseChange_eq_baseChange]
  simpa only [map_natCast] using hasRelativePositionLE_baseChange_iff (R' := 𝕎 K')
    (Submonoid.powers (p : 𝕎 K)) (hξ := hK) (hξ' := by rwa [map_natCast])

/-- **A lattice has finitely many types.** For a `W(A)`-lattice `Λ`, only finitely many families `μ`
bound the quotient type of the base change of `Λ` to some perfect field over `A`. -/
theorem finite_setOf_hasQuotientTypeLE_awayNatCastBaseChange {A : Type*} [CommRing A]
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A))) :
    {μ : ι → ℕ | ∃ (K : Type v) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p) (φ : A →+* K),
      (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ}.Finite := by
  classical
  -- Some `p ^ m` multiplies the standard basis into `Λ`. Then the total of such a `μ` is at most
  -- that of the constant family `m`.
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Submodule.FG.exists_smul_mem_of_le_span (Submonoid.powers (p : 𝕎 A))
    (Submodule.fg_span (Set.finite_range fun i : ι ↦
      (Pi.single i 1 : ι → Localization.Away (p : 𝕎 A)))) (M := Λ.toSubmodule)
    (by rw [Λ.span_eq_top]; exact Set.subset_univ _)
  suffices h : {μ : ι → ℕ | ∑ i, μ i ≤ ∑ _ : ι, m}.Finite by
    refine h.subset ?_
    rintro μ ⟨K, _, _, _, φ, h⟩
    have huK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
    have hmK : diagonal (fun _ ↦ (m : ℤ)) huK ≤ Λ.awayNatCastBaseChange (WittVector.map φ) := by
      refine (diagonal_const_natCast_le_iff m huK).mpr fun v hv ↦ ?_
      choose c hc using mem_standard.mp hv
      have hv : (p ^ m : 𝕎 K) • v = ∑ i, c i • (Localization.awayNatCastMap p
          (WittVector.map φ)).compLeft ι ((p ^ m : 𝕎 A) • Pi.single i 1) := by
        ext j
        simp [← hc, Finset.sum_apply, Pi.single_apply, Algebra.smul_def, mul_comm]
      rw [hv]
      exact Submodule.sum_smul_mem _ _ fun i _ ↦
        compLeft_mem_awayNatCastBaseChange _ (hm _ (Submodule.subset_span ⟨i, rfl⟩))
    -- The total of `μ` is the length of `W(K)^ι ⧸ Λ_K`, a quotient of `W(K)^ι ⧸ p ^ m W(K)^ι`.
    have hl := length_relQuotient_eq_add hmK h.le_standard
    rw [h.length_relQuotient, (hasQuotientTypeLE_diagonal (WittVector.irreducible p) _
      (fun _ : ι ↦ m)).length_relQuotient] at hl
    exact_mod_cast le_add_self.trans hl.ge
  exact (Set.Finite.pi' fun _ ↦ Set.finite_Iic _).subset fun μ h i ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h

end QuotientType

/-! ### Unions of Schubert bounds -/

variable {n : ℕ}

variable (p n) in
/-- **The union `Gr_S` of the Schubert bounds `Gr_{≤μ}` for `μ ∈ S`.** Its points over a perfect
ring `A` with `p = 0` are the lattices `Λ` such that, for every ring map from `A` to a perfect field
`K` of characteristic `p`, the base change of `Λ` to `K` has quotient type at most some member of
`S`, which may depend on the map. If `A` is a field, then `Λ` lies in a single `Gr_{≤μ}`, but in
general it need not. In contrast to `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor`,
which is defined on all reduced rings, the inclusion `Λ ⊆ W(A)ⁿ` is not part of the definition,
since it is automatic over a perfect ring. -/
noncomputable def schubertUnionWittLatticeSubfunctor (S : Set (Fin n → ℕ)) :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ | ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
    ∃ μ ∈ S, (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ}
  map f Λ hΛ K _ _ _ φ := by
    rw [perfectWittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
    exact hΛ (φ.comp f.hom.hom)

variable {S T : Set (Fin n → ℕ)} {μ : Fin n → ℕ}
  {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} {Λ : (perfectWittLatticeFunctor p n).obj A}

/-- A lattice lies in `Gr_S` exactly when, at every map to a perfect field, its quotient type is at
most some member of `S`. -/
theorem mem_schubertUnionWittLatticeSubfunctor :
    Λ ∈ (schubertUnionWittLatticeSubfunctor p n S).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        ∃ μ ∈ S, (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ :=
  Iff.rfl

/-- For `S = {μ}`, the union `Gr_S` is the Schubert bound `Gr_{≤μ}`. -/
@[simp]
theorem mem_schubertUnionWittLatticeSubfunctor_singleton_iff :
    Λ ∈ (schubertUnionWittLatticeSubfunctor p n {μ}).obj A ↔
      Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj
        ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A) := by
  have : PerfectRing
      ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A).obj p :=
    (isPerfectFpAlgebra_iff.mp A.property).1
  rw [mem_schubertWittLatticeSubfunctor_iff_forall_perfectField,
    mem_schubertUnionWittLatticeSubfunctor]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  -- The two sides differ only in that `A` is considered as a perfect or as a reduced ring.
  rfl

/-- The empty union has points only over the zero ring. -/
@[simp]
theorem mem_schubertUnionWittLatticeSubfunctor_empty_iff :
    Λ ∈ (schubertUnionWittLatticeSubfunctor p n ∅).obj A ↔ Subsingleton A.obj := by
  rw [mem_schubertUnionWittLatticeSubfunctor]
  refine ⟨fun h ↦ not_nontrivial_iff_subsingleton.mp fun _ ↦ ?_,
    fun _ K _ _ _ φ ↦ (not_nontrivial A.obj φ.domain_nontrivial).elim⟩
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal A.obj
  obtain ⟨K, _, _, _, φ, -⟩ :=
    𝔪.exists_ringHom_perfectField_ker_eq (isPerfectFpAlgebra_iff.mp A.property).2
  obtain ⟨_, hμ, -⟩ := h φ
  exact hμ

/-- **The points of `Gr_S` over a perfect field** are the lattices whose quotient type is at most
some member of `S`, that is, the union of the points of `Gr_{≤μ}` for `μ ∈ S`. -/
theorem mem_schubertUnionWittLatticeSubfunctor_iff_exists_hasQuotientTypeLE {K : Type u} [Field K]
    [CharP K p] [PerfectRing K p] (hK : isPerfectFpAlgebra p (.of K))
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (schubertUnionWittLatticeSubfunctor p n S).obj ⟨.of K, hK⟩ ↔
      ∃ μ ∈ S, Λ.HasQuotientTypeLE μ := by
  refine ⟨fun h ↦ ?_, fun ⟨μ, hμ, h⟩ L _ _ _ φ ↦
    ⟨μ, hμ, (hasQuotientTypeLE_awayNatCastBaseChange_map_iff φ).mpr h⟩⟩
  obtain ⟨μ, hμ, h⟩ := h (RingHom.id K)
  exact ⟨μ, hμ, (hasQuotientTypeLE_awayNatCastBaseChange_map_iff (RingHom.id K)).mp h⟩

/-- If every member of `S` is at most a member of `T` in the dominance order, then `Gr_S` is
contained in `Gr_T`. -/
theorem schubertUnionWittLatticeSubfunctor_le (h : ∀ μ ∈ S, ∃ ν ∈ T, ∑ i, μ i = ∑ i, ν i ∧
    ∀ k, ∑ i, min k (ν i) ≤ ∑ i, min k (μ i)) :
    schubertUnionWittLatticeSubfunctor.{u} p n S ≤ schubertUnionWittLatticeSubfunctor p n T := by
  intro A Λ hΛ K _ _ _ φ
  obtain ⟨μ, hμ, hμΛ⟩ := hΛ φ
  obtain ⟨ν, hν, hsum, hmin⟩ := h μ hμ
  exact ⟨ν, hν, hμΛ.mono hsum hmin⟩

/-- `Gr_S` increases with `S`. -/
@[gcongr]
theorem schubertUnionWittLatticeSubfunctor_mono (h : S ⊆ T) :
    schubertUnionWittLatticeSubfunctor.{u} p n S ≤ schubertUnionWittLatticeSubfunctor p n T :=
  schubertUnionWittLatticeSubfunctor_le fun μ hμ ↦ ⟨μ, h hμ, rfl, fun _ ↦ le_rfl⟩

/-! ### Closedness -/

/-- The locus in `Spec A` where the quotient type of a lattice over a perfect ring `A` is at most
`μ` is closed. This is the closedness of `Gr_{≤μ}`, evaluated at maps to perfect fields. -/
private theorem exists_ideal_hasQuotientTypeLE_iff (μ : Fin n → ℕ)
    (Λ : (perfectWittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔ I ≤ RingHom.ker φ := by
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff μ Λ
  refine ⟨I, fun K _ _ _ φ ↦ ?_⟩
  have : PerfectRing (CommRingCat.of K) p := ‹PerfectRing K p›
  have h := hI (A' := ⟨.of K, isReducedFpAlgebra_of_charP⟩)
    (ObjectProperty.homMk (CommRingCat.ofHom φ))
  rwa [mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE] at h

/-- **The union `Gr_S` is closed**, for every set `S`, finite or not. For a lattice `Λ` over a
perfect ring `A` there is an ideal `I` of `A` such that a map `f : A → B` of perfect rings carries
`Λ` into `Gr_S` exactly when `f` kills `I`. -/
theorem exists_ideal_map_mem_schubertUnionWittLatticeSubfunctor_iff (S : Set (Fin n → ℕ))
    (Λ : (perfectWittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ {B : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ B),
      (perfectWittLatticeFunctor p n).map f Λ ∈ (schubertUnionWittLatticeSubfunctor p n S).obj B ↔
        I ≤ RingHom.ker f.hom.hom := by
  -- Only finitely many members of `S` matter for `Λ`. Take the product of the ideals `J μ` which
  -- cut out their loci.
  have hT := (finite_setOf_hasQuotientTypeLE_awayNatCastBaseChange.{u} Λ).subset
    (Set.inter_subset_right (s := S))
  choose J hJ using fun μ ↦ exists_ideal_hasQuotientTypeLE_iff μ Λ
  refine ⟨∏ μ ∈ hT.toFinset, J μ, fun {B} f ↦ ?_⟩
  -- The criterion at a perfect field, where the kernel is a prime ideal.
  have key {K : Type u} [Field K] [CharP K p] [PerfectRing K p] (φ : B.obj →+* K) :
      (∃ μ ∈ S, (((perfectWittLatticeFunctor p n).map f Λ).awayNatCastBaseChange
        (WittVector.map φ)).HasQuotientTypeLE μ) ↔
          ∏ μ ∈ hT.toFinset, J μ ≤ RingHom.ker (φ.comp f.hom.hom) := by
    rw [perfectWittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp,
      (RingHom.ker_isPrime _).prod_le]
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff]
    exact ⟨fun ⟨μ, hμ, h⟩ ↦ ⟨μ, ⟨hμ, K, ‹_›, ‹_›, ‹_›, _, h⟩, (hJ μ _).mp h⟩,
      fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ.1, (hJ μ _).mpr h⟩⟩
  refine ⟨fun h a ha ↦ eq_zero_of_forall_map_perfectField_eq_zero p
    (isPerfectFpAlgebra_iff.mp B.property).2 fun K _ _ _ φ ↦ (key φ).mp (h φ) ha,
    fun h K _ _ _ φ ↦ (key φ).mpr fun a ha ↦ ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (h ha), map_zero]

/-- **Membership in `Gr_S` is tested on jointly injective families.** Let `f k : A → B k` be maps of
perfect rings which are jointly injective. A lattice over `A` lies in `Gr_S` exactly when its base
change to every `B k` does. -/
theorem forall_map_mem_schubertUnionWittLatticeSubfunctor_iff {κ : Type*}
    {B : κ → (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : ∀ k, A ⟶ B k)
    (hf : Function.Injective (RingHom.pi fun k ↦ (f k).hom.hom)) :
    (∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ ∈
        (schubertUnionWittLatticeSubfunctor p n S).obj (B k)) ↔
      Λ ∈ (schubertUnionWittLatticeSubfunctor p n S).obj A := by
  refine ⟨fun h ↦ ?_, fun h k ↦ (schubertUnionWittLatticeSubfunctor p n S).map (f k) h⟩
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_schubertUnionWittLatticeSubfunctor_iff S Λ
  have := (hI (𝟙 A)).mpr fun a ha ↦ (injective_iff_map_eq_zero _).mp hf a <|
    funext fun k ↦ (hI (f k)).mp (h k) ha
  rwa [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at this

/-! ### The boundary of a Schubert bound -/

/-- **The boundary of `Gr_{≤μ}`.** The union of the `Gr_{≤ν}` for all `ν` strictly below `μ` in the
dominance order consists of the lattices whose quotient type at every map to a perfect field is at
most `μ`, but not equal to `μ`. By
`TauCeti.AffineGrassmannian.exists_ideal_map_mem_schubertUnionWittLatticeSubfunctor_iff` it is
closed. -/
theorem mem_schubertUnionWittLatticeSubfunctor_boundary_iff :
    Λ ∈ (schubertUnionWittLatticeSubfunctor p n {ν | ∑ i, ν i = ∑ i, μ i ∧
        (∀ k, ∑ i, min k (μ i) ≤ ∑ i, min k (ν i)) ∧
          ∃ k, ∑ i, min k (μ i) < ∑ i, min k (ν i)}).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ∧
          ¬ (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientType μ := by
  rw [mem_schubertUnionWittLatticeSubfunctor]
  refine forall₄_congr fun K _ _ _ ↦ forall_congr' fun φ ↦ ?_
  rw [and_congr_right HasQuotientTypeLE.not_hasQuotientType_iff]
  exact (and_iff_right_of_imp fun ⟨_, hν, h⟩ ↦ h.mono hν.1 hν.2.1).symm

/-- **The boundary of `Gr_{≤μ}` over a perfect field.** Over a perfect field, the union of the
`Gr_{≤ν}` for all `ν` strictly below `μ` in the dominance order is the complement in `Gr_{≤μ}` of
the locus `Gr_μ` of exact type `μ`. -/
theorem mem_schubertUnionWittLatticeSubfunctor_boundary_iff_notMem {K : Type u} [Field K]
    [CharP K p] [PerfectRing K p] (hK : isPerfectFpAlgebra p (.of K))
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (schubertUnionWittLatticeSubfunctor p n {ν | ∑ i, ν i = ∑ i, μ i ∧
        (∀ k, ∑ i, min k (μ i) ≤ ∑ i, min k (ν i)) ∧
          ∃ k, ∑ i, min k (μ i) < ∑ i, min k (ν i)}).obj ⟨.of K, hK⟩ ↔
      Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj
          ⟨.of K, isPerfectFpAlgebra_le_isReducedFpAlgebra _ hK⟩ ∧
        Λ ∉ (schubertCellWittLatticeSubfunctor p n μ).obj
          ⟨.of K, isPerfectFpAlgebra_le_isReducedFpAlgebra _ hK⟩ := by
  rw [mem_schubertUnionWittLatticeSubfunctor_iff_exists_hasQuotientTypeLE,
    mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE,
    mem_schubertCellWittLatticeSubfunctor_iff_hasQuotientType]
  rw [and_congr_right HasQuotientTypeLE.not_hasQuotientType_iff]
  exact (and_iff_right_of_imp fun ⟨_, hν, h⟩ ↦ h.mono hν.1 hν.2.1).symm

end TauCeti.AffineGrassmannian
