/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Matrix
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Tower
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.Nilpotent.Reduced
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Simple abelian varieties

A simple abelian variety has positive dimension and has only the zero and whole abelian
subvarieties over the ground field. A proper closed abelian subvariety has strictly smaller
dimension. Consequently every abelian variety of dimension one is simple, whereas a product of
two positive-dimensional abelian varieties is not simple.

A nonzero homomorphism `f : A ⟶ B` into a simple abelian variety is surjective, so `B` has
dimension at most that of `A`. When also `dim A ≤ dim B`, such an `f` is an isogeny. In particular
the nonzero endomorphisms of a simple abelian variety are exactly its self-isogenies, and its
endomorphism ring is a domain.

With rational coefficients, every nonzero homomorphism into a simple abelian variety from one of at
most the same dimension is an isomorphism, being a nonzero rational multiple of an isogeny. Hence
every nonzero element of the rational endomorphism algebra `End0 A = ℚ ⊗ End A` of a simple abelian
variety is a unit. A simple abelian variety has positive dimension, so `End0 A` is moreover
nontrivial (`AbelianVariety.nontrivial_end0`): its units are exactly its nonzero elements and it is
a division ring, in every characteristic.

A simple abelian variety has no power `Bⁿ` with at least two factors of a positive-dimensional `B`
as a retract with rational coefficients, as happens when it is isogenous to such a power: the
rational endomorphism algebra of `Bⁿ` is an algebra of `n × n` matrices over `End0 B`, which has
nonzero nilpotent elements, and these would embed into the division algebra `End0 A`. Directly, a
power with at least two factors is not simple: either it is zero-dimensional, or the inclusion of a
factor is a closed immersion that is not an isomorphism.

## Main results

* `AbelianVariety.exists_isSimple_isClosedImmersion`: an abelian variety of nonzero dimension has a
  simple abelian subvariety.
* `AbelianVariety.IsSimple.of_baseChange` shows that simplicity descends along field extensions.
* `AbelianVariety.IsSimple.baseChange_of_isAlgClosed` transfers simplicity over an algebraically
  closed extension to every algebraic extension of the ground field.
* `AbelianVariety.IsSimple.of_isIsogeny` shows that the source of an isogeny onto a simple
  abelian variety is simple.
* `AbelianVariety.IsIsogeny.isSimple_iff` gives invariance of simplicity under isogeny.
* `AbelianVariety.IsSimple.surjective_of_ne_one`: a nonzero homomorphism into a simple abelian
  variety is surjective.
* `AbelianVariety.IsSimple.dim_le_of_ne_one`: a simple abelian variety has dimension at most that
  of the source of any nonzero homomorphism into it.
* `AbelianVariety.IsSimple.dim_eq_zero_or_exists_iso_of_eq_comp`: an abelian subvariety contained in
  a simple abelian subvariety is zero-dimensional or equal to it.
* `AbelianVariety.IsSimple.isIsogeny_iff_ne_one`: a homomorphism into a simple abelian variety of
  dimension at least that of the source is an isogeny exactly when it is nonzero.
* `AbelianVariety.IsSimple.isDomain_end`: the endomorphism ring of a simple abelian variety is a
  domain.
* `AbelianVariety.IsSimple.isIso_of_ne_zero`: with rational coefficients, a nonzero homomorphism
  into a simple abelian variety from one of at most the same dimension is an isomorphism.
* `AbelianVariety.IsSimple.isUnit_of_ne_zero`: every nonzero element of `End0 A` is a unit.
* `AbelianVariety.IsSimple.isUnit_iff_ne_zero`: the units of `End0 A` are exactly its nonzero
  elements.
* `AbelianVariety.IsSimple.divisionRingEnd0`: `End0 A` is a division ring.
* `AbelianVariety.IsSimple.isLocalRing_end_withCoefficients`: the endomorphism ring of a simple
  abelian variety in the category of abelian varieties with rational homomorphisms is local.
* `AbelianVariety.not_isSimple_of_comp_eq_id_piObj_const`: an abelian variety having a power with
  at least two factors of a positive-dimensional abelian variety as a retract with rational
  coefficients is not simple.
* `AbelianVariety.not_isSimple_piObj_const`: a power with at least two factors is not simple.

## References

* For the reverse isogeny in `IsIsogeny.isSimple_iff` we use `IsIsogeny.exists_comp_eq_mulBy_deg`,
  the integral quasi-inverse of Milne, *Abelian Varieties* (2008), I, Remark 8.6.
* J. S. Milne, [*Abelian Varieties*, Chapter I, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf).
  The statement that a nonzero endomorphism of a simple abelian variety is an isogeny is the first
  step of the proof that its endomorphism algebra is a division algebra.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- An abelian variety is simple over its ground field if it has nonzero dimension and its only
closed abelian subvarieties are the zero variety and itself. -/
structure IsSimple (A : AbelianVariety K) : Prop where
  /-- A simple abelian variety has nonzero dimension. -/
  dim_ne_zero : A.dim ≠ 0
  /-- Every closed abelian subvariety of a simple abelian variety has dimension zero or is the
  whole variety. -/
  dim_eq_zero_or_isIso {B : AbelianVariety K} (i : B ⟶ A) :
    IsClosedImmersion (Hom.toSchemeHom i) → B.dim = 0 ∨ IsIso i

/-- A simple abelian variety has positive dimension. -/
theorem IsSimple.dim_pos (hA : IsSimple A) : 0 < A.dim :=
  lt_of_le_of_ne A.dim_nonneg hA.dim_ne_zero.symm

/-- The trivial abelian variety is not simple. -/
@[simp]
theorem not_isSimple_trivial : ¬ IsSimple (trivial K) :=
  fun h ↦ h.dim_ne_zero (dim_trivial K)

/-- A proper closed abelian subvariety has strictly smaller dimension. -/
theorem dim_lt_of_isClosedImmersion_of_not_isIso (i : B ⟶ A)
    [IsClosedImmersion (Hom.toSchemeHom i)]
    (hi : ¬ IsIso i) : B.dim < A.dim := by
  have he := (Hom.toSchemeHom i).isClosedEmbedding
  have hd : ¬ DenseRange (Hom.toSchemeHom i) := by
    intro hd
    have : IsDominant (Hom.toSchemeHom i) := ⟨hd⟩
    have := surjective_of_isDominant_of_isClosed_range (Hom.toSchemeHom i) he.isClosed_range
    have := isIso_of_isClosedImmersion_of_surjective (Hom.toSchemeHom i)
    exact hi (isIso_of_isIso_toSchemeHom i)
  exact he.isInducing.topologicalKrullDim_lt hd
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType B.toOver.hom)

/-- An abelian variety of nonzero dimension has a simple abelian subvariety. -/
theorem exists_isSimple_isClosedImmersion (hA : A.dim ≠ 0) :
    ∃ (B : AbelianVariety K) (i : B ⟶ A), IsSimple B ∧ IsClosedImmersion (Hom.toSchemeHom i) := by
  induction hd : A.dim using WellFoundedLT.induction generalizing A with
  | ind d ih =>
  by_cases h : IsSimple A
  · exact ⟨A, 𝟙 A, h, by rw [Hom.toSchemeHom_id]; infer_instance⟩
  -- Otherwise `A` has a proper abelian subvariety `C` of nonzero dimension.
  obtain ⟨C, i, hi, hC, hiso⟩ : ∃ (C : AbelianVariety K) (i : C ⟶ A),
      IsClosedImmersion (Hom.toSchemeHom i) ∧ C.dim ≠ 0 ∧ ¬ IsIso i := by
    by_contra! h'
    exact h ⟨hA, fun i hi ↦ or_iff_not_imp_left.mpr (h' _ i hi)⟩
  obtain ⟨B, j, hB, hj⟩ := ih _ (hd ▸ dim_lt_of_isClosedImmersion_of_not_isIso i hiso) hC rfl
  exact ⟨B, j ≫ i, hB, by rw [Hom.toSchemeHom_comp]; infer_instance⟩

/-- Simplicity is preserved by isomorphisms over the ground field. -/
theorem IsSimple.of_iso (hA : IsSimple A) (e : A ≅ B) : IsSimple B := by
  refine ⟨dim_eq_of_iso e ▸ hA.dim_ne_zero, fun i hi ↦ ?_⟩
  have hcomp : IsClosedImmersion (Hom.toSchemeHom (i ≫ e.inv)) := by
    rw [Hom.toSchemeHom_comp]
    infer_instance
  rcases hA.dim_eq_zero_or_isIso (i ≫ e.inv) hcomp with h | h
  · exact Or.inl h
  · exact Or.inr ((isIso_comp_right_iff i e.inv).mp h)

/-- Isomorphic abelian varieties are simple simultaneously. -/
theorem isSimple_iff_of_iso (e : A ≅ B) : IsSimple A ↔ IsSimple B :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

variable {L : Type u} [Field L] [Algebra K L] in
/-- Simplicity descends along every extension of the ground field. -/
theorem IsSimple.of_baseChange (h : (A.baseChange L).IsSimple) : A.IsSimple := by
  have hA := A.dim_baseChange L
  refine ⟨fun hz ↦ h.dim_ne_zero (hA.trans hz), fun {B} i hi ↦ ?_⟩
  have hB := B.dim_baseChange L
  rcases h.dim_eq_zero_or_isIso (Hom.baseChange i L) inferInstance with hz | hiso
  · exact .inl (hB.symm.trans hz)
  · right
    by_contra hn
    have he := dim_eq_of_iso (asIso (Hom.baseChange i L))
    exact (dim_lt_of_isClosedImmersion_of_not_isIso i hn).ne (hB.symm.trans (he.trans hA))

/-- Simplicity over an algebraically closed extension implies simplicity over every
algebraic extension of the ground field. -/
theorem IsSimple.baseChange_of_isAlgClosed {M : Type u} [Field M] [Algebra K M] [IsAlgClosed M]
    (h : (A.baseChange M).IsSimple) (L : Type u) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : (A.baseChange L).IsSimple := by
  let i : L →ₐ[K] M := IsAlgClosed.lift
  let _ := i.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algHom i
  exact (h.of_iso (A.baseChangeTowerIso L M).symm).of_baseChange

/-- Every abelian variety of dimension one is simple. -/
theorem isSimple_of_dim_eq_one (hA : A.dim = 1) : IsSimple A := by
  refine ⟨hA ▸ one_ne_zero, fun {B} i hi ↦ ?_⟩
  by_cases h : IsIso i
  · exact Or.inr h
  · left
    have hB := dim_lt_of_isClosedImmersion_of_not_isIso i h
    rw [hA] at hB
    have hle : B.dim ≤ 0 := (ENat.WithBot.lt_add_one_iff (m := 0)).mp (by simpa using hB)
    exact hle.antisymm B.dim_nonneg

/-- The product of two abelian varieties of nonzero dimension is not simple. -/
theorem not_isSimple_prod (hA : A.dim ≠ 0) (hB : B.dim ≠ 0) : ¬ IsSimple (A.prod B) := by
  let i : A ⟶ A.prod B := prod.lift (𝟙 A) 1
  have : IsClosedImmersion (Hom.toSchemeHom (𝟙 A)) := by
    rw [Hom.toSchemeHom_id]
    infer_instance
  have hclosed : IsClosedImmersion (Hom.toSchemeHom i) :=
    prod.isClosedImmersion_toSchemeHom_lift_of_fst (𝟙 A) (1 : A ⟶ B)
  intro h
  rcases h.dim_eq_zero_or_isIso i hclosed with hz | hi
  · exact hA hz
  · have hd := dim_eq_of_iso (asIso i)
    rw [dim_prod] at hd
    exact hB (A.dim_add_cancel.mp (hd.symm.trans (add_zero _).symm))

/-! ### Homomorphisms into a simple abelian variety -/

/-- A homomorphism into a simple abelian variety is surjective unless it is the zero
homomorphism, written `1`. -/
theorem IsSimple.surjective_of_ne_one (hB : IsSimple B) {f : A ⟶ B} (hf : f ≠ 1) :
    Surjective (Hom.toSchemeHom f) :=
  surjective_of_ne_one_of_dim_eq_zero_or_isIso f hf
    (hB.dim_eq_zero_or_isIso (imageι f) inferInstance)

/-- A simple abelian variety has dimension at most that of the source of any nonzero
homomorphism into it. -/
theorem IsSimple.dim_le_of_ne_one (hB : IsSimple B) {f : A ⟶ B} (hf : f ≠ 1) :
    B.dim ≤ A.dim :=
  have := hB.surjective_of_ne_one hf
  dim_le_of_surjective f

/-- A closed immersion of abelian varieties that factors through a homomorphism `j` from a simple
abelian variety `A` has zero-dimensional source, or is `j` up to an isomorphism of the sources. -/
theorem IsSimple.dim_eq_zero_or_exists_iso_of_eq_comp (hA : IsSimple A) {C : AbelianVariety K}
    {i : B ⟶ C} [hi : IsClosedImmersion (Hom.toSchemeHom i)] {p : B ⟶ A} {j : A ⟶ C}
    (h : i = p ≫ j) : B.dim = 0 ∨ ∃ e : B ≅ A, i = e.hom ≫ j := by
  have : IsClosedImmersion (Hom.toSchemeHom p ≫ Hom.toSchemeHom j) := by
    rwa [← Hom.toSchemeHom_comp, ← h]
  refine (hA.dim_eq_zero_or_isIso p (IsClosedImmersion.of_comp _ (Hom.toSchemeHom j))).imp_right
    fun (_ : IsIso p) ↦ ⟨asIso p, h⟩

/-- A homomorphism into a simple abelian variety whose dimension is at least that of the source
is an isogeny exactly when it is nonzero. For endomorphisms of a simple abelian variety the
dimension condition holds trivially. -/
theorem IsSimple.isIsogeny_iff_ne_one (hB : IsSimple B) {f : A ⟶ B} (hdim : A.dim ≤ B.dim) :
    IsIsogeny f ↔ f ≠ 1 := by
  refine ⟨fun hf h ↦ not_isIsogeny_one hB.dim_ne_zero (h ▸ hf), fun hf ↦ ?_⟩
  have := hB.surjective_of_ne_one hf
  exact isIsogeny_of_surjective_of_dim_eq f (hdim.antisymm (hB.dim_le_of_ne_one hf))

/-- The endomorphism ring of a simple abelian variety is a domain. -/
theorem IsSimple.isDomain_end (hA : IsSimple A) : IsDomain (End A) := by
  have hiff (x : End A) : IsIsogeny (End.toHom x) ↔ x ≠ 0 := by
    rw [hA.isIsogeny_iff_ne_one le_rfl, ne_eq, ne_eq, ← End.toHom_inj, End.toHom_zero]
  have : Nontrivial (End A) := ⟨1, 0, (hiff 1).mp (End.toHom_one (A := A) ▸ isIsogeny_id A)⟩
  have : NoZeroDivisors (End A) := by
    refine ⟨fun {x y} hxy ↦ ?_⟩
    by_contra h
    rw [not_or] at h
    refine (hiff (x * y)).mp ?_ hxy
    rw [End.toHom_mul]
    exact ((hiff y).mpr h.2).comp ((hiff x).mpr h.1)
  exact NoZeroDivisors.to_isDomain _

/-- A nonzero homomorphism with rational coefficients into a simple abelian variety, from an
abelian variety of at most the same dimension, is an isomorphism: it is a nonzero rational
multiple of an isogeny. -/
theorem IsSimple.isIso_of_ne_zero {X Y : WithCoefficients ℚ K} (hY : IsSimple Y.toAbelianVariety)
    (hdim : X.toAbelianVariety.dim ≤ Y.toAbelianVariety.dim) {f : X ⟶ Y} (hf : f ≠ 0) :
    IsIso f := by
  obtain ⟨n, g, hn, hg⟩ :=
    CoefficientHom.exists_zsmul_eq_ofHom (WithCoefficients.homLinearEquiv X Y f)
  refine (WithCoefficients.isIso_iff_isIsogeny_of_zsmul_eq_ofHom hn hg).mpr
    ((hY.isIsogeny_iff_ne_one hdim).mpr ?_)
  rintro rfl
  rw [CoefficientHom.ofHom_one, ← map_zsmul, LinearEquiv.map_eq_zero_iff,
    ← Int.cast_smul_eq_zsmul ℚ, smul_eq_zero_iff_right (Int.cast_ne_zero.mpr hn)] at hg
  exact hf hg

/-- Every nonzero element of the rational endomorphism algebra of a simple abelian variety is a
unit. -/
theorem IsSimple.isUnit_of_ne_zero (hA : IsSimple A) {x : End0 A} (hx : x ≠ 0) : IsUnit x := by
  let X : WithCoefficients ℚ K := ⟨A⟩
  let e := WithCoefficients.endAlgEquiv X
  have hy : (e.symm x).asHom ≠ 0 := fun h ↦ hx (by
    have h0 : e.symm x = 0 := CategoryTheory.End.ext (by rw [h, CategoryTheory.End.zero_asHom])
    rw [← e.apply_symm_apply x, h0, map_zero])
  have := hA.isIso_of_ne_zero (X := X) (Y := X) le_rfl hy
  simpa only [AlgEquiv.apply_symm_apply] using
    ((CategoryTheory.isUnit_iff_isIso (e.symm x)).mpr this).map e

/-- An element of the rational endomorphism algebra of a simple abelian variety is a unit exactly
when it is nonzero. -/
theorem IsSimple.isUnit_iff_ne_zero (hA : IsSimple A) {x : End0 A} : IsUnit x ↔ x ≠ 0 :=
  have := nontrivial_end0 hA.dim_ne_zero
  ⟨IsUnit.ne_zero (M₀ := End0 A), hA.isUnit_of_ne_zero⟩

/-- The rational endomorphism algebra of a simple abelian variety is a division ring. The structure
extends the ring structure of `End0 A`, its casts from `ℚ` and `ℚ≥0` are the algebra map of the
tensor product, and its actions of `ℚ` and `ℚ≥0` are the scalar actions of the tensor product, so
the induced `ℚ`- and `ℚ≥0`-algebra structures are definitionally the existing ones. -/
noncomputable abbrev IsSimple.divisionRingEnd0 (hA : IsSimple A) : DivisionRing (End0 A) :=
  have := nontrivial_end0 hA.dim_ne_zero
  let base : DivisionRing (End0 A) :=
    DivisionRing.ofIsUnitOrEqZero fun _ ↦ or_iff_not_imp_right.mpr hA.isUnit_of_ne_zero
  { base with
    ratCast q := algebraMap ℚ (End0 A) q
    ratCast_def q := by
      -- The division on the right is that of `base`, so `map_div₀` must find `base` as the
      -- division ring structure of `End0 A`.
      let : DivisionRing (End0 A) := base
      -- The cast on the left is the field being defined; unfold it to the algebra map.
      change algebraMap ℚ (End0 A) q = _
      conv_lhs => rw [← Rat.num_div_den q]
      rw [map_div₀, map_intCast, map_natCast]
    nnratCast q := algebraMap ℚ (End0 A) q
    nnratCast_def q := by
      -- As for `ratCast_def`: divide in `base`, and unfold the cast being defined.
      let : DivisionRing (End0 A) := base
      change algebraMap ℚ (End0 A) q = _
      conv_lhs => rw [← NNRat.num_div_den q]
      rw [NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, map_div₀, map_natCast,
        map_natCast]
    nnqsmul := (· • ·)
    nnqsmul_def q a := by
      -- Unfold the action and the cast being defined to the tensor-product action and algebra
      -- map, so that the `ℚ`-algebra lemmas apply.
      change q • a = algebraMap ℚ (End0 A) q * a
      rw [← Algebra.smul_def, ← smul_one_smul ℚ q a, NNRat.smul_def, mul_one]
    qsmul := (· • ·)
    qsmul_def q a := Algebra.smul_def q a }

/-- In the category of abelian varieties with rational homomorphisms, the endomorphism ring of a
simple abelian variety is local: it is a division ring. -/
theorem IsSimple.isLocalRing_end_withCoefficients {X : WithCoefficients ℚ K}
    (hX : IsSimple X.toAbelianVariety) : IsLocalRing (CategoryTheory.End X) := by
  let := hX.divisionRingEnd0
  exact (WithCoefficients.endAlgEquiv X).symm.toRingEquiv.isLocalRing

/-! ### Invariance under isogeny -/

/-- The source of an isogeny onto a simple abelian variety is simple. -/
theorem IsSimple.of_isIsogeny (h : B.IsSimple) {f : A ⟶ B} (hf : IsIsogeny f) :
    A.IsSimple := by
  refine ⟨hf.dim_eq ▸ h.dim_ne_zero, fun {C} i hi ↦ ?_⟩
  by_cases hz : C.dim = 0
  · exact .inl hz
  right
  -- A positive-dimensional subvariety cannot map to zero under a finite homomorphism.
  have hne : i ≫ f ≠ 1 := by
    intro he
    have := hf.isFinite
    have hfin : IsFinite (Hom.toSchemeHom (i ≫ f)) := by
      rw [Hom.toSchemeHom_comp]
      infer_instance
    rw [he, Hom.toSchemeHom_one] at hfin
    exact hz ((isFinite_toOver_hom_iff C).mp (IsFinite.of_comp _ B.zeroSection))
  by_contra hn
  exact (dim_lt_of_isClosedImmersion_of_not_isIso i hn).not_ge
    (hf.dim_eq.le.trans (h.dim_le_of_ne_one hne))

/-- Isogenous abelian varieties are simple simultaneously. -/
theorem IsIsogeny.isSimple_iff {f : A ⟶ B} (hf : IsIsogeny f) :
    A.IsSimple ↔ B.IsSimple := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_isIsogeny hf⟩
  obtain ⟨g, hfg, -⟩ := hf.exists_comp_eq_mulBy_deg
  have hcomp : IsIsogeny (f ≫ g) := by
    rw [hfg]
    exact isIsogeny_mulBy A (Int.natCast_ne_zero.mpr (deg_pos hf).ne')
  exact h.of_isIsogeny ((isIsogeny_comp_iff f g hf.dim_eq.ge).mp hcomp).2

/-! ### Powers are not simple -/

section Power

open CoefficientHom

/-- **A simple abelian variety has no nontrivial power as a factor up to isogeny.** Let `B` be a
positive-dimensional abelian variety and `n` an index type with at least two elements. If the
power `∏ᶜ fun _ : n ↦ B` is a retract of `A` with rational coefficients, through `g : Bⁿ → A` and
`f : A → Bⁿ` with `f ∘ g = id`, as happens when `A` and `Bⁿ` are isogenous, then `A` is not
simple. -/
theorem not_isSimple_of_comp_eq_id_piObj_const {n : Type*} [Finite n]
    (hn : 1 < Nat.card n) (hB : B.dim ≠ 0) {f : CoefficientHom ℚ A (∏ᶜ fun _ : n ↦ B)}
    {g : CoefficientHom ℚ (∏ᶜ fun _ : n ↦ B) A} (hgf : comp g f = id ℚ _) : ¬ IsSimple A := by
  classical
  intro hA
  have := Fintype.ofFinite n
  have := nontrivial_end0 hB
  have := nontrivial_end0 hA.dim_ne_zero
  let X := ∏ᶜ fun _ : n ↦ B
  -- Conjugation by `f` carries rational endomorphisms of the power to those of `A`,
  -- multiplicatively and injectively.
  let c (y : End0 X) : End0 A := endEquiv ℚ A (comp f (comp ((endEquiv ℚ X).symm y) g))
  have hc_mul (y z : End0 X) : c y * c z = c (y * z) := by
    simp only [c, ← endEquiv_comp, endEquiv_symm_mul, comp_assoc]
    rw [← comp_assoc g f, hgf, id_comp]
  have hc_ne (y : End0 X) (hy : y ≠ 0) : c y ≠ 0 := by
    intro h
    refine hy ((endEquiv ℚ X).symm.injective ?_)
    have h' : comp f (comp ((endEquiv ℚ X).symm y) g) = 0 :=
      (endEquiv ℚ A).injective (by rw [map_zero]; exact h)
    calc (endEquiv ℚ X).symm y = comp g (comp (comp f (comp ((endEquiv ℚ X).symm y) g)) f) := by
          rw [comp_assoc, comp_assoc, hgf, comp_id, ← comp_assoc, hgf, id_comp]
      _ = (endEquiv ℚ X).symm 0 := by
          rw [h', map_zero, LinearMap.zero_apply, map_zero, map_zero]
  -- Since `End0 A` is a division algebra, `End0 X` has no nonzero nilpotent elements, whereas it
  -- is a matrix algebra of size at least two over the nontrivial `End0 B`.
  have hc_sq (y : End0 X) (hy : y * y = 0) : y = 0 := by
    by_contra h
    refine hc_ne y h (((hA.isUnit_of_ne_zero (hc_ne y h)).mul_right_eq_zero (M₀ := End0 A)).mp ?_)
    rw [hc_mul, hy]
    simp only [c, map_zero, LinearMap.zero_apply]
  have : IsReduced (End0 X) :=
    (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun y hy ↦ hc_sq y ((sq y).symm.trans hy)
  have : IsReduced (Matrix n n (End0 B)) :=
    isReduced_of_injective (end0PiAlgEquivMatrix B n).symm (end0PiAlgEquivMatrix B n).symm.injective
  have := Finite.one_lt_card_iff_nontrivial.mp hn
  have := Matrix.subsingleton_of_isReduced (m := n) (A := End0 B)
  exact false_of_nontrivial_of_subsingleton n

/-- A power `∏ᶜ fun _ : n ↦ B` of an abelian variety with at least two factors is not simple. -/
theorem not_isSimple_piObj_const {n : Type*} [Finite n] (hn : 1 < Nat.card n) :
    ¬ IsSimple (∏ᶜ fun _ : n ↦ B) := by
  -- The inclusion of a factor is a closed immersion. If `B` is zero-dimensional, so is the power,
  -- which is then not simple; otherwise the inclusion is not an isomorphism, by dimension count.
  classical
  intro h
  obtain ⟨j⟩ := (Nat.card_pos_iff.mp (zero_lt_one.trans hn)).1
  let i := piι (fun _ : n ↦ B) j
  have : IsClosedImmersion (Hom.toSchemeHom i ≫ Hom.toSchemeHom (Pi.π (fun _ : n ↦ B) j)) := by
    rw [← Hom.toSchemeHom_comp, piι_π_self, Hom.toSchemeHom_id]
    infer_instance
  have hclosed : IsClosedImmersion (Hom.toSchemeHom i) :=
    IsClosedImmersion.of_comp _ (Hom.toSchemeHom (Pi.π (fun _ : n ↦ B) j))
  rcases h.dim_eq_zero_or_isIso i hclosed with hB | hi
  · exact h.dim_ne_zero (by rw [dim_piObj_const, hB, mul_zero])
  · have hd := dim_eq_of_iso (asIso i)
    have hB : B.dim ≠ 0 := by rw [hd]; exact h.dim_ne_zero
    rw [dim_piObj_const, ← finrank_tangentSpace_eq_dim B] at hd
    rw [← finrank_tangentSpace_eq_dim B] at hB
    norm_cast at hd hB
    exact hn.ne' (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hB)
      (by rw [one_mul]; exact hd.symm))

end Power

end TauCeti.AlgebraicGeometry.AbelianVariety
