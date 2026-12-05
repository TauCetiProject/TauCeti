/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.GL2Borel` and its diagonal projection `TauCeti.GL2Borel.diag` define the two levels.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
-- The coset equivalences use unimodular rows over a quotient of stable range at most one.
public import TauCeti.LinearAlgebra.Unimodular
public import TauCeti.RingTheory.StableRange
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.Setoid.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.Surjective

/-!
# The congruence levels `K₀(I)` and `K₁(I)` of `GL₂`

Let `A` be a commutative ring and `I` an ideal of `A`. The **congruence levels** of `GL₂(A)` are

* `K₀(I) = {(a b; c d) ∈ GL₂(A) : c ∈ I}`, the preimage under reduction modulo `I` of the Borel
  subgroup `TauCeti.GL2Borel` of `GL₂(A ⧸ I)`, and
* `K₁(I) = {γ ∈ K₀(I) : d - 1 ∈ I}`, the kernel of the lower-right character
  `TauCeti.GL2K0.lowerRight : K₀(I) →* (A ⧸ I)ˣ`, which is the second diagonal entry of the
  reduction modulo `I`.

When `A` is the valuation ring of a nonarchimedean local field and `I = 𝔭ᵉ`, these are the levels
at which newforms and Hecke operators for `GL₂` are defined, and `K₀(𝔭ᵉ)` is the unit group of
the standard Eichler order of level `𝔭ᵉ`.

Both levels are read off from the **bottom row modulo `I`** (`TauCeti.bottomRowMod`). The bottom
row of an invertible matrix is unimodular, and the bottom row of `γ' γ⁻¹` is the bottom row of
`γ'` times `γ⁻¹`. So, over every commutative ring, `γ` and `γ'` lie in one right coset of `K₁(I)`
exactly when their bottom rows agree modulo `I`, and in one right coset of `K₀(I)` exactly when
they agree up to a unit of `A ⧸ I`. When `A ⧸ I` has Bass stable range at most one, as it does when
it is semilocal, elementary matrices act transitively on its unimodular rows and lift to
elementary matrices over `A`. This supplies a lift for the coset equivalences, which identify

* `K₁(I)\GL₂(A)` with the unimodular rows of `(A ⧸ I)²` (`TauCeti.GL2K1.rightCosetEquiv`), and
* `K₀(I)\GL₂(A)` with the projective line `ℙ¹(A ⧸ I)`, the unimodular rows modulo `(A ⧸ I)ˣ`
  (`TauCeti.GL2K0.rightCosetEquiv`), modelled as the orbits of `(A ⧸ I)ˣ` on
  `TauCeti.Module.unimodularSubMulAction`.

The relative index `[K₀(I) : K₁(I)]` is the number of units of `A ⧸ I`.

## Main definitions

* `TauCeti.GL2K0 I`, `TauCeti.GL2K1 I`: the congruence levels of `GL₂(A)`.
* `TauCeti.GL2K0.lowerRight`: the lower-right entry modulo `I`, a character of `K₀(I)` with kernel
  `K₁(I)`.
* `TauCeti.bottomRowMod I γ`: the bottom row of `γ` modulo `I`.

## Main results

* `TauCeti.GL2K0.mem_iff`, `TauCeti.GL2K1.mem_iff`: the entry conditions.
* `TauCeti.GL2K0_mono`, `TauCeti.GL2K1_mono`: the levels are monotone in `I`.
* `TauCeti.GL2K1.ker_map_le`: the kernel of reduction modulo `I` lies in `K₁(I)`.
* `TauCeti.GL2K1.rightRel_iff`, `TauCeti.GL2K0.rightRel_iff`: right cosets are determined by the
  bottom row modulo `I`, exactly or up to a unit, over every commutative ring.
* `TauCeti.GL2K1.rightCosetEquiv`, `TauCeti.GL2K0.rightCosetEquiv`: if unimodular rows lift
  to bottom rows, the right cosets are the unimodular rows of `(A ⧸ I)²` and the points of
  `ℙ¹(A ⧸ I)`. The lift exists when the quotient has stable range at most one
  (`TauCeti.exists_bottomRowMod_eq_of_hasStableRangeLE`).

## References

* J. Voight, *Quaternion Algebras*, GTM 288, §26.4, for the projective line over a ring.
-/

public section

namespace TauCeti

open Matrix

universe u

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The congruence level `K₀(I)` of `GL₂(A)`: the matrices whose lower-left entry lies in `I`,
that is, the preimage of the Borel subgroup of `GL₂(A ⧸ I)` under reduction modulo `I`. -/
def GL2K0 : Subgroup (GL (Fin 2) A) :=
  (GL2Borel (A ⧸ I)).comap (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I))

namespace GL2K0

variable {I}

/-- `g ∈ K₀(I)` exactly when its lower-left entry lies in `I`. -/
@[simp]
theorem mem_iff {g : GL (Fin 2) A} :
    g ∈ GL2K0 I ↔ (g : Matrix (Fin 2) (Fin 2) A) 1 0 ∈ I := by
  rw [GL2K0, Subgroup.mem_comap, GL2Borel.mem_iff, Matrix.GeneralLinearGroup.map_apply,
    Ideal.Quotient.eq_zero_iff_mem]

variable (I)

/-- The **lower-right character** of `K₀(I)`: the lower-right entry modulo `I`, which is a unit
of `A ⧸ I`. It is the second diagonal entry of the reduction modulo `I`, an element of the Borel
subgroup of `GL₂(A ⧸ I)`. -/
def lowerRight : GL2K0 I →* (A ⧸ I)ˣ :=
  (MonoidHom.snd _ _).comp <| GL2Borel.diag.comp <|
    (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).subgroupComap (GL2Borel (A ⧸ I))

@[simp]
theorem val_lowerRight (g : GL2K0 I) :
    ((lowerRight I g : (A ⧸ I)ˣ) : A ⧸ I) =
      Ideal.Quotient.mk I (((g : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) 1 1) := by
  -- `lowerRight` is the composite of `diag` with the restriction of the reduction map to
  -- `GL2K0 I`, which is the comap defining `GL2K0 I`.
  exact (GL2Borel.diag_snd_val _).trans (Matrix.GeneralLinearGroup.map_apply _ _ _ _)

end GL2K0

/-- The congruence level `K₁(I)` of `GL₂(A)`: the matrices whose lower-left entry lies in `I`
and whose lower-right entry is `1` modulo `I`, that is, the kernel of the lower-right character of
`K₀(I)`. -/
def GL2K1 : Subgroup (GL (Fin 2) A) :=
  (GL2K0.lowerRight I).ker.map (GL2K0 I).subtype

namespace GL2K1

variable {I}

/-- `g ∈ K₁(I)` exactly when its lower-left entry lies in `I` and its lower-right entry is `1`
modulo `I`. -/
@[simp]
theorem mem_iff {g : GL (Fin 2) A} :
    g ∈ GL2K1 I ↔ (g : Matrix (Fin 2) (Fin 2) A) 1 0 ∈ I ∧
      (g : Matrix (Fin 2) (Fin 2) A) 1 1 - 1 ∈ I := by
  rw [← GL2K0.mem_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g.property, ?_⟩
    rw [Subgroup.coe_subtype, ← Ideal.Quotient.eq, ← GL2K0.val_lowerRight,
      MonoidHom.mem_ker.mp hg, Units.val_one, map_one]
  · rintro ⟨hg, h⟩
    refine ⟨⟨g, hg⟩, MonoidHom.mem_ker.mpr (Units.ext ?_), rfl⟩
    rw [GL2K0.val_lowerRight, Units.val_one, ← map_one (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq.mpr h

variable (I)

theorem le_GL2K0 : GL2K1 I ≤ GL2K0 I :=
  Subgroup.map_subtype_le _

/-- Inside `K₀(I)`, the level `K₁(I)` is the kernel of the lower-right character. -/
theorem subgroupOf_GL2K0 : (GL2K1 I).subgroupOf (GL2K0 I) = (GL2K0.lowerRight I).ker :=
  Subgroup.comap_map_eq_self_of_injective (GL2K0 I).subtype_injective _

instance normal_subgroupOf_GL2K0 : ((GL2K1 I).subgroupOf (GL2K0 I)).Normal := by
  rw [subgroupOf_GL2K0]
  infer_instance

/-- The index of `K₁(I)` in `K₀(I)` is the number of values of the lower-right character. -/
theorem relIndex_GL2K0 :
    (GL2K1 I).relIndex (GL2K0 I) = Nat.card (GL2K0.lowerRight I).range := by
  rw [Subgroup.relIndex, subgroupOf_GL2K0, Subgroup.index_ker]

end GL2K1

/-! ### Monotonicity and the kernel of reduction -/

/-- `K₀` is monotone in the ideal. -/
theorem GL2K0_mono : Monotone (GL2K0 (A := A)) :=
  fun _ _ hIJ _ hg ↦ GL2K0.mem_iff.mpr (hIJ (GL2K0.mem_iff.mp hg))

/-- `K₁` is monotone in the ideal. -/
theorem GL2K1_mono : Monotone (GL2K1 (A := A)) := fun _ _ hIJ _ hg ↦
  GL2K1.mem_iff.mpr ⟨hIJ (GL2K1.mem_iff.mp hg).1, hIJ (GL2K1.mem_iff.mp hg).2⟩

/-- `K₀` of the unit ideal is all of `GL₂(A)`. -/
@[simp]
theorem GL2K0_top : GL2K0 (⊤ : Ideal A) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ GL2K0.mem_iff.mpr Submodule.mem_top

/-- `K₁` of the unit ideal is all of `GL₂(A)`. -/
@[simp]
theorem GL2K1_top : GL2K1 (⊤ : Ideal A) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ GL2K1.mem_iff.mpr ⟨Submodule.mem_top, Submodule.mem_top⟩

/-- The kernel of reduction modulo `I` is contained in `K₁(I)`. -/
theorem GL2K1.ker_map_le :
    (Matrix.GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker ≤ GL2K1 I := by
  intro g hg
  rw [Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff] at hg
  simpa using And.intro (hg 1 0) (hg 1 1)

/-! ### The bottom row modulo `I` -/

/-- The bottom row of `g ∈ GL₂(A)`, reduced modulo `I`. It determines the right coset of `g`
modulo `K₁(I)`. -/
def bottomRowMod (g : GL (Fin 2) A) : Fin 2 → A ⧸ I :=
  fun j ↦ Ideal.Quotient.mk I ((g : Matrix (Fin 2) (Fin 2) A) 1 j)

@[simp]
theorem bottomRowMod_apply (g : GL (Fin 2) A) (j : Fin 2) :
    bottomRowMod I g j = Ideal.Quotient.mk I ((g : Matrix (Fin 2) (Fin 2) A) 1 j) :=
  (rfl)

/-- The bottom row modulo `I` is the bottom row of the reduction modulo `I`. -/
theorem bottomRowMod_eq (g : GL (Fin 2) A) :
    bottomRowMod I g =
      ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g : GL (Fin 2) (A ⧸ I)) :
        Matrix (Fin 2) (Fin 2) (A ⧸ I)) 1 := by
  ext j
  rw [bottomRowMod_apply, Matrix.GeneralLinearGroup.map_apply]

/-- The bottom row of a product is the bottom row of the first factor times the second factor. -/
theorem bottomRowMod_mul (g h : GL (Fin 2) A) :
    bottomRowMod I (g * h) = bottomRowMod I g ᵥ*
      ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) h : GL (Fin 2) (A ⧸ I)) :
        Matrix (Fin 2) (Fin 2) (A ⧸ I)) := by
  ext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- The bottom row of an invertible matrix is unimodular modulo every ideal. -/
theorem isUnimodular_bottomRowMod (g : GL (Fin 2) A) :
    Module.IsUnimodular (A ⧸ I) (bottomRowMod I g) := by
  rw [bottomRowMod_eq]
  exact Matrix.isUnimodular_apply_of_isUnit_det
    (Matrix.isUnits_det_units (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g)) 1

/-- The bottom row of `g` modulo `I` is the unit row `(0, 1)` times the reduction of `g`. -/
private theorem single_one_vecMul_map (g : GL (Fin 2) A) :
    Pi.single 1 1 ᵥ* ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g :
      GL (Fin 2) (A ⧸ I)) : Matrix (Fin 2) (Fin 2) (A ⧸ I)) = bottomRowMod I g := by
  ext j
  rw [Matrix.single_one_vecMul, Matrix.row_apply, bottomRowMod_eq]

namespace GL2K1

variable {I}

/-- An element lies in `K₁(I)` exactly when its bottom row is `(0, 1)` modulo `I`. -/
theorem mem_iff_bottomRowMod {g : GL (Fin 2) A} :
    g ∈ GL2K1 I ↔ bottomRowMod I g = Pi.single 1 1 := by
  simp [funext_iff, Fin.forall_fin_two, Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.eq]

/-- **Right cosets of `K₁(I)`**: over every commutative ring, `g` and `g'` lie in one right coset
`K₁(I) g` exactly when their bottom rows agree modulo `I`. -/
theorem rightRel_iff {g g' : GL (Fin 2) A} :
    QuotientGroup.rightRel (GL2K1 I) g g' ↔ bottomRowMod I g = bottomRowMod I g' := by
  rw [QuotientGroup.rightRel_apply, mem_iff_bottomRowMod, bottomRowMod_mul, map_inv,
    Matrix.GeneralLinearGroup.vecMul_eq_iff_eq_vecMul_inv, inv_inv, single_one_vecMul_map, eq_comm]

end GL2K1

namespace GL2K0

variable {I}

/-- An element lies in `K₀(I)` exactly when its bottom row is a unit multiple of `(0, 1)`
modulo `I`. -/
theorem mem_iff_bottomRowMod {g : GL (Fin 2) A} :
    g ∈ GL2K0 I ↔ ∃ u : (A ⧸ I)ˣ, bottomRowMod I g = u • Pi.single 1 1 := by
  constructor
  · intro hg
    refine ⟨lowerRight I ⟨g, hg⟩, funext fun j ↦ ?_⟩
    fin_cases j
    · simpa [Ideal.Quotient.eq_zero_iff_mem] using mem_iff.mp hg
    · simp [Units.smul_def]
  · rintro ⟨u, hu⟩
    have h0 := congrFun hu 0
    rw [bottomRowMod_apply, Pi.smul_apply, Pi.single_eq_of_ne (by decide), smul_zero,
      Ideal.Quotient.eq_zero_iff_mem] at h0
    exact mem_iff.mpr h0

/-- **Right cosets of `K₀(I)`**: over every commutative ring, `g` and `g'` lie in one right coset
`K₀(I) g` exactly when their bottom rows agree modulo `I` up to a unit of `A ⧸ I`. -/
theorem rightRel_iff {g g' : GL (Fin 2) A} :
    QuotientGroup.rightRel (GL2K0 I) g g' ↔
      ∃ u : (A ⧸ I)ˣ, u • bottomRowMod I g = bottomRowMod I g' := by
  rw [QuotientGroup.rightRel_apply, mem_iff_bottomRowMod]
  refine exists_congr fun u ↦ ?_
  rw [bottomRowMod_mul, map_inv, Matrix.GeneralLinearGroup.vecMul_eq_iff_eq_vecMul_inv, inv_inv,
    Units.smul_def, Matrix.smul_vecMul, single_one_vecMul_map, ← Units.smul_def, eq_comm]

end GL2K0

/-! ### The image of the lower-right character -/

/-- The lower-right character of `K₀(I)` is surjective over every commutative ring: for lifts `a`
of `w⁻¹` and `d` of `w`, the matrix `(a 1; ad - 1 d)` has determinant `1`, lies in `K₀(I)` and has
lower-right entry `d`. -/
theorem GL2K0.lowerRight_surjective : Function.Surjective (GL2K0.lowerRight I) := by
  intro w
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((w⁻¹ : (A ⧸ I)ˣ) : A ⧸ I)
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (w : A ⧸ I)
  have hc : a * d - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, ha, hd, map_one, Units.inv_mul]
  refine ⟨⟨Matrix.GeneralLinearGroup.mk'' !![a, 1; a * d - 1, d] (by simp),
    GL2K0.mem_iff.mpr (by simpa using hc)⟩, Units.ext ?_⟩
  simp [hd]

/-- **The index of `K₁(I)` in `K₀(I)`** is the number of units of `A ⧸ I`. -/
theorem GL2K1.relIndex_GL2K0_eq_card_units :
    (GL2K1 I).relIndex (GL2K0 I) = Nat.card (A ⧸ I)ˣ := by
  rw [GL2K1.relIndex_GL2K0, MonoidHom.range_eq_top_of_surjective _
    (GL2K0.lowerRight_surjective I), Subgroup.card_top]

/-- The index of `K₁(I)` in `GL₂(A)` is the number of units of `A ⧸ I` times the index of
`K₀(I)` in `GL₂(A)`. -/
theorem GL2K1.index_eq_card_units_mul_index_GL2K0 :
    (GL2K1 I).index = Nat.card (A ⧸ I)ˣ * (GL2K0 I).index := by
  rw [← GL2K1.relIndex_GL2K0_eq_card_units, Subgroup.relIndex_mul_index (GL2K1.le_GL2K0 I)]

/-! ### Lifting over a quotient of stable range at most one -/

/-- Over a quotient of stable range at most one, every unimodular pair lifts to the bottom
row of an elementary matrix. -/
theorem exists_bottomRowMod_eq_of_hasStableRangeLE (h : HasStableRangeLE (A ⧸ I) 1)
    {v : Fin 2 → A ⧸ I} (hv : Module.IsUnimodular (A ⧸ I) v) :
    ∃ g : GL (Fin 2) A, bottomRowMod I g = v := by
  obtain ⟨g, -, hg⟩ := h.exists_mem_elementarySubgroup_map_row_eq
    (by simp) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hv 1
  exact ⟨g, hg⟩

/-- When every unimodular row lifts to a bottom row, the bottom row modulo `I` identifies
the right cosets of `K₁(I)` with the unimodular rows of `(A ⧸ I)²`. -/
noncomputable def GL2K1.rightCosetEquiv
    (hlift : ∀ v : Fin 2 → A ⧸ I, Module.IsUnimodular (A ⧸ I) v →
      ∃ g : GL (Fin 2) A, bottomRowMod I g = v) :
    Quotient (QuotientGroup.rightRel (GL2K1 I)) ≃
      {v : Fin 2 → A ⧸ I // Module.IsUnimodular (A ⧸ I) v} := by
  let f (g : GL (Fin 2) A) :
      {v : Fin 2 → A ⧸ I // Module.IsUnimodular (A ⧸ I) v} :=
    ⟨bottomRowMod I g, isUnimodular_bottomRowMod I g⟩
  refine (Quotient.congrRight (r' := Setoid.ker f) fun g g' ↦ ?_).trans
    (Setoid.quotientKerEquivOfSurjective f ?_)
  · rw [Setoid.ker_def, GL2K1.rightRel_iff, Subtype.ext_iff]
  · intro v
    obtain ⟨g, hg⟩ := hlift v.val v.property
    exact ⟨g, Subtype.ext hg⟩

/-- The right coset of a matrix maps to its bundled bottom row modulo `I`. -/
@[simp]
theorem GL2K1.rightCosetEquiv_mk
    (hlift : ∀ v : Fin 2 → A ⧸ I, Module.IsUnimodular (A ⧸ I) v →
      ∃ g : GL (Fin 2) A, bottomRowMod I g = v) (g : GL (Fin 2) A) :
    GL2K1.rightCosetEquiv I hlift (Quotient.mk _ g) =
      ⟨bottomRowMod I g, isUnimodular_bottomRowMod I g⟩ :=
  (rfl)

/-- A matrix represents the inverse image of a unimodular row exactly when its bottom row
modulo `I` is that row. -/
@[simp]
theorem GL2K1.rightCosetEquiv_symm_eq_mk_iff
    (hlift : ∀ v : Fin 2 → A ⧸ I, Module.IsUnimodular (A ⧸ I) v →
      ∃ g : GL (Fin 2) A, bottomRowMod I g = v)
    (v : {v : Fin 2 → A ⧸ I // Module.IsUnimodular (A ⧸ I) v}) (g : GL (Fin 2) A) :
    (GL2K1.rightCosetEquiv I hlift).symm v = Quotient.mk _ g ↔ v.val = bottomRowMod I g := by
  rw [Equiv.symm_apply_eq, GL2K1.rightCosetEquiv_mk, Subtype.ext_iff]

/-- When every unimodular row lifts to a bottom row, the bottom row modulo `I` identifies the
right cosets of `K₀(I)` with the points of `ℙ¹(A ⧸ I)`, the rows up to a unit of `A ⧸ I`. -/
noncomputable def GL2K0.rightCosetEquiv
    (hlift : ∀ v : Fin 2 → A ⧸ I, Module.IsUnimodular (A ⧸ I) v →
      ∃ g : GL (Fin 2) A, bottomRowMod I g = v) :
    Quotient (QuotientGroup.rightRel (GL2K0 I)) ≃
      MulAction.orbitRel.Quotient (A ⧸ I)ˣ
        (TauCeti.Module.unimodularSubMulAction (A ⧸ I) (Fin 2 → A ⧸ I)) := by
  let f (g : GL (Fin 2) A) :
      MulAction.orbitRel.Quotient (A ⧸ I)ˣ
        (TauCeti.Module.unimodularSubMulAction (A ⧸ I) (Fin 2 → A ⧸ I)) :=
    Quotient.mk _ ⟨bottomRowMod I g,
      TauCeti.Module.mem_unimodularSubMulAction.mpr (isUnimodular_bottomRowMod I g)⟩
  refine (Quotient.congrRight (r' := Setoid.ker f) fun g g' ↦ ?_).trans
    (Setoid.quotientKerEquivOfSurjective f ?_)
  · rw [Setoid.ker_def, GL2K0.rightRel_iff]
    have horbit : f g' = f g ↔ ∃ u : (A ⧸ I)ˣ, u • bottomRowMod I g = bottomRowMod I g' :=
      (Quotient.eq.trans MulAction.orbitRel_apply).trans (exists_congr fun _ ↦ Subtype.ext_iff)
    exact horbit.symm.trans eq_comm
  · rintro ⟨v⟩
    obtain ⟨g, hg⟩ := hlift v.val (TauCeti.Module.mem_unimodularSubMulAction.mp v.property)
    exact ⟨g, congrArg (Quotient.mk _) (Subtype.ext hg)⟩

/-- A matrix's right coset maps to the unit orbit of its bottom row modulo `I`. -/
@[simp]
theorem GL2K0.rightCosetEquiv_mk
    (hlift : ∀ v : Fin 2 → A ⧸ I, Module.IsUnimodular (A ⧸ I) v →
      ∃ g : GL (Fin 2) A, bottomRowMod I g = v) (g : GL (Fin 2) A) :
    GL2K0.rightCosetEquiv I hlift (Quotient.mk _ g) =
      Quotient.mk _ ⟨bottomRowMod I g,
        TauCeti.Module.mem_unimodularSubMulAction.mpr (isUnimodular_bottomRowMod I g)⟩ :=
  (rfl)

/-- A matrix represents the inverse image of a projective point exactly when its bottom row
modulo `I` is a unit multiple of the chosen row of the point. -/
@[simp]
theorem GL2K0.rightCosetEquiv_symm_eq_mk_iff
    (hlift : ∀ v : Fin 2 → A ⧸ I, Module.IsUnimodular (A ⧸ I) v →
      ∃ g : GL (Fin 2) A, bottomRowMod I g = v)
    (v : TauCeti.Module.unimodularSubMulAction (A ⧸ I) (Fin 2 → A ⧸ I)) (g : GL (Fin 2) A) :
    (GL2K0.rightCosetEquiv I hlift).symm (Quotient.mk _ v) = Quotient.mk _ g ↔
      ∃ u : (A ⧸ I)ˣ, u • v.val = bottomRowMod I g := by
  rw [Equiv.symm_apply_eq, GL2K0.rightCosetEquiv_mk, eq_comm, Quotient.eq, MulAction.orbitRel_apply]
  exact exists_congr fun _ ↦ Subtype.ext_iff

end TauCeti
