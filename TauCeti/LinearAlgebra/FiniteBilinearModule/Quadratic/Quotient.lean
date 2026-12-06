/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Quotient
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Quotients of finite quadratic modules

The quadratic map descends modulo any subgroup of its radical. Restricting to the orthogonal
complement of a quadratic-isotropic subgroup `H` gives the induced quadratic form on `H^⊥ / H`.
The underlying bilinear module is its bilinear orthogonal quotient.

## Main definitions

* `TauCeti.FiniteQuadraticModule.quotientOfLeQuadraticRadical`: descent of the quadratic map.
* `TauCeti.FiniteQuadraticModule.orthogonalQuotient`: the quadratic module induced on
  `H^⊥ / H` by a quadratic-isotropic subgroup `H`.  Its underlying bilinear module is
  `TauCeti.FiniteBilinearModule.orthogonalQuotient`, as recorded by
  `TauCeti.FiniteQuadraticModule.orthogonalQuotient_toFiniteBilinearModule`.
* `TauCeti.FiniteQuadraticModule.orthogonalQuotientCongr`: the canonical isometry between the
  orthogonal quotients along equal subgroups.
* `TauCeti.FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv`: transport of an orthogonal
  quotient along an isometry carrying one isotropic subgroup onto another.
-/

public section

universe u v

namespace TauCeti.FiniteQuadraticModule

variable (A : FiniteQuadraticModule)

/-! ## Quotients by isotropic subgroups -/

variable {A} in
/-- A quadratic-isotropic subgroup contained in the radical of the polar pairing lies in the
radical of the quadratic map. This is the exact condition needed to descend the quadratic map to
the quotient. -/
theorem IsIsotropic.toIntSubmodule_le_quadraticRadical {K : AddSubgroup A}
    (hK : A.IsIsotropic K) (hKrad : K ≤ A.toFiniteBilinearModule.radical) :
    K.toIntSubmodule ≤ A.quadratic.radical := by
  intro x hx
  refine ⟨(A.isIsotropic_def.mp hK) x hx, ?_⟩
  ext y
  rw [QuadraticMap.polarBilin_apply_apply, A.polar_eq_pairing, LinearMap.zero_apply]
  exact A.toFiniteBilinearModule.mem_radical_iff x |>.mp (hKrad hx) y

/-- A subgroup contained in the radical of the quadratic map is quadratic-isotropic. -/
theorem isIsotropic_of_toIntSubmodule_le_quadraticRadical {K : AddSubgroup A}
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) : A.IsIsotropic K :=
  A.isIsotropic_def.mpr fun _ hx ↦ (hK hx).1

/-- A subgroup contained in the radical of the quadratic map is contained in the radical of the
polar pairing. -/
theorem le_radical_of_toIntSubmodule_le_quadraticRadical {K : AddSubgroup A}
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    K ≤ A.toFiniteBilinearModule.radical := by
  intro x hx
  rw [A.toFiniteBilinearModule.mem_radical_iff]
  intro y
  rw [← A.polar_eq_pairing, ← QuadraticMap.polarBilin_apply_apply, (hK hx).2,
    LinearMap.zero_apply]

/-- The finite quadratic module obtained by quotienting by a subgroup contained in the radical of
the quadratic map. That radical consists of the isotropic elements of the radical of the polar
pairing, so this is exactly the condition making the quadratic map descend.

The underlying bilinear module is the corresponding quotient of the polar pairing, while the
quadratic map is Mathlib's `QuadraticMap.lift`.

Exposed for the same reason as `FiniteBilinearModule.quotientOfLeRadical`: so that its carrier
reduces to the `Submodule` quotient and maps out of it are definable. -/
@[expose] noncomputable def quotientOfLeQuadraticRadical (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    FiniteQuadraticModule where
  toFiniteBilinearModule := A.toFiniteBilinearModule.quotientOfLeRadical K
    (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK)
  quadratic := A.quadratic.lift K.toIntSubmodule hK
  polar_eq_pairing' x y := by
    unfold FiniteBilinearModule.quotientOfLeRadical
    induction x using Submodule.Quotient.induction_on with | H x =>
    induction y using Submodule.Quotient.induction_on with | H y =>
    change QuadraticMap.polar (A.quadratic.lift K.toIntSubmodule hK)
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      A.toFiniteBilinearModule.quotientOfLeRadicalBilin K
        (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK)
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
    rw [QuadraticMap.polar_lift_mk, A.toFiniteBilinearModule.quotientOfLeRadicalBilin_mk,
      A.polar_eq_pairing]

/-- The quotient map onto a quadratic quotient by a subgroup of the quadratic radical. -/
noncomputable def quotientOfLeQuadraticRadicalMk (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    A →+ A.quotientOfLeQuadraticRadical K hK :=
  K.toIntSubmodule.mkQ.toAddMonoidHom

/-- The quotient map sends an element to its quotient class. -/
theorem quotientOfLeQuadraticRadicalMk_apply (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) (x : A) :
    A.quotientOfLeQuadraticRadicalMk K hK x = Submodule.Quotient.mk x :=
  Submodule.mkQ_apply K.toIntSubmodule x

/-- The quotient quadratic map is represented by the original quadratic map. -/
@[simp]
theorem quotientOfLeQuadraticRadical_quadratic_mk (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) (x : A) :
    (A.quotientOfLeQuadraticRadical K hK).quadratic
      (A.quotientOfLeQuadraticRadicalMk K hK x) = A.quadratic x :=
  QuadraticMap.lift_mk hK x

/-- The quotient polar pairing is represented by the original pairing. -/
@[simp]
theorem quotientOfLeQuadraticRadical_pairing_mk (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) (x y : A) :
    (A.quotientOfLeQuadraticRadical K hK).toFiniteBilinearModule.pairing
      (A.quotientOfLeQuadraticRadicalMk K hK x)
      (A.quotientOfLeQuadraticRadicalMk K hK y) =
        A.toFiniteBilinearModule.pairing x y := by
  -- The quotient pairing *is* the descended polar pairing; unfold the opaque `CharacterModule`
  -- alias so that its representative lemma applies.
  change A.toFiniteBilinearModule.quotientOfLeRadicalBilin K
      (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK)
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = _
  exact A.toFiniteBilinearModule.quotientOfLeRadicalBilin_mk K
    (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK) x y

/-- The quotient map onto a quadratic quotient is surjective. -/
theorem quotientOfLeQuadraticRadicalMk_surjective (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    Function.Surjective (A.quotientOfLeQuadraticRadicalMk K hK) :=
  K.toIntSubmodule.mkQ_surjective

/-- Every element of a quadratic quotient is the class of a representative. -/
@[elab_as_elim]
theorem quotientOfLeQuadraticRadical_induction_on (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical)
    {motive : A.quotientOfLeQuadraticRadical K hK → Prop}
    (q : A.quotientOfLeQuadraticRadical K hK)
    (mk : ∀ x : A, motive (A.quotientOfLeQuadraticRadicalMk K hK x)) : motive q := by
  obtain ⟨x, rfl⟩ := A.quotientOfLeQuadraticRadicalMk_surjective K hK q
  exact mk x

/-- A representative has zero class in a quadratic quotient exactly when it belongs to the
subgroup being divided out. -/
@[simp]
theorem quotientOfLeQuadraticRadicalMk_eq_zero_iff (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) (x : A) :
    A.quotientOfLeQuadraticRadicalMk K hK x = 0 ↔ x ∈ K := by
  -- Expose the canonical quotient map to apply Mathlib's zero-class criterion.
  change Submodule.Quotient.mk x = 0 ↔ x ∈ K.toIntSubmodule
  exact Submodule.Quotient.mk_eq_zero K.toIntSubmodule

/-- Two representatives have the same class in a quadratic quotient exactly when they differ by an
element of the subgroup being divided out. -/
@[simp]
theorem quotientOfLeQuadraticRadicalMk_eq_iff (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) (x y : A) :
    A.quotientOfLeQuadraticRadicalMk K hK x =
      A.quotientOfLeQuadraticRadicalMk K hK y ↔ x - y ∈ K := by
  rw [← sub_eq_zero, ← map_sub, A.quotientOfLeQuadraticRadicalMk_eq_zero_iff K hK]

/-- Taking the polar bilinear module commutes with quotienting by a subgroup of the quadratic
radical. -/
@[simp]
theorem quotientOfLeQuadraticRadical_toFiniteBilinearModule (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    (A.quotientOfLeQuadraticRadical K hK).toFiniteBilinearModule =
      A.toFiniteBilinearModule.quotientOfLeRadical K
        (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK) := by
  rfl

/-- The quadratic quotient is nondegenerate exactly when the subgroup contains the radical of the
polar pairing. -/
theorem isNondegenerate_quotientOfLeQuadraticRadical_iff (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    (A.quotientOfLeQuadraticRadical K hK).IsNondegenerate ↔
      A.toFiniteBilinearModule.radical ≤ K :=
  A.toFiniteBilinearModule.isNondegenerate_quotientOfLeRadical_iff K
    (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK)

/-- The order of a quadratic quotient is the index of the subgroup being divided out. -/
theorem card_quotientOfLeQuadraticRadical (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    Nat.card (A.quotientOfLeQuadraticRadical K hK) = K.index :=
  A.toFiniteBilinearModule.card_quotientOfLeRadical K
    (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK)

/-! ### The induced quadratic form on `H^⊥ / H` -/

/-- The copy of a quadratic-isotropic subgroup in its orthogonal complement lies in the radical of
the quadratic map restricted to that complement. -/
theorem addSubgroupOf_orthogonalComplement_le_quadraticRadical {H : AddSubgroup A}
    (hH : A.IsIsotropic H) :
    (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).toIntSubmodule ≤
      (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).quadratic.radical :=
  IsIsotropic.toIntSubmodule_le_quadraticRadical (hH.addSubgroupOf _)
    (A.toFiniteBilinearModule.addSubgroupOf_orthogonalComplement_le_radical_restrict H)

/-- The finite quadratic module induced on `H^⊥ / H` by a quadratic-isotropic subgroup `H`.

The form is first restricted to `H^⊥`; the copy of `H` there lies in the radical of the restricted
quadratic map, so the restricted form descends to the quotient.

Exposed for the same reason as `quotientOfLeQuadraticRadical`: so that its carrier reduces to the
`Submodule` quotient and maps out of it are definable. -/
@[expose] noncomputable def orthogonalQuotient (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    FiniteQuadraticModule :=
  (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).quotientOfLeQuadraticRadical
    (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_quadraticRadical hH)

/-- **The underlying bilinear module of a quadratic orthogonal quotient** is the bilinear
orthogonal quotient.  Both are the restriction of the form to `H^⊥` divided by the copy of `H`
inside it, so the two constructions agree. -/
@[simp]
theorem orthogonalQuotient_toFiniteBilinearModule (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).toFiniteBilinearModule =
      A.toFiniteBilinearModule.orthogonalQuotient H := (rfl)

/-- The additive equivalence from a quadratic orthogonal quotient to its underlying bilinear
orthogonal quotient. -/
noncomputable def orthogonalQuotientUnderlyingEquiv (A : FiniteQuadraticModule.{u})
    (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    A.orthogonalQuotient H hH ≃+ A.toFiniteBilinearModule.orthogonalQuotient H := by
  rw [A.orthogonalQuotient_toFiniteBilinearModule H hH]

/-- The quotient map from `H^⊥` onto its induced quadratic quotient. -/
noncomputable def orthogonalQuotientMk (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    A.toFiniteBilinearModule.orthogonalComplement H →+
      A.orthogonalQuotient H hH :=
  quotientOfLeQuadraticRadicalMk
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_quadraticRadical hH)

/-- The orthogonal-quotient map sends an element of `H^⊥` to its quotient class. -/
theorem orthogonalQuotientMk_apply (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.orthogonalQuotientMk H hH x = Submodule.Quotient.mk x := by
  unfold orthogonalQuotientMk
  exact quotientOfLeQuadraticRadicalMk_apply
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_quadraticRadical hH) x

/-- The equivalence with the underlying bilinear orthogonal quotient commutes with the quotient
maps. -/
@[simp]
theorem orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk (H : AddSubgroup A)
    (hH : A.IsIsotropic H) (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.orthogonalQuotientUnderlyingEquiv H hH (A.orthogonalQuotientMk H hH x) =
      A.toFiniteBilinearModule.orthogonalQuotientMk H x := by
  unfold orthogonalQuotientUnderlyingEquiv FiniteQuadraticModule.orthogonalQuotientMk
  unfold quotientOfLeQuadraticRadicalMk
  rw [A.toFiniteBilinearModule.orthogonalQuotientMk_apply]
  exact Submodule.mkQ_apply _ _

/-- The inverse equivalence from the underlying bilinear orthogonal quotient commutes with the
quotient maps. -/
@[simp]
theorem orthogonalQuotientUnderlyingEquiv_symm_orthogonalQuotientMk (H : AddSubgroup A)
    (hH : A.IsIsotropic H) (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    (A.orthogonalQuotientUnderlyingEquiv H hH).symm
        (A.toFiniteBilinearModule.orthogonalQuotientMk H x) =
      A.orthogonalQuotientMk H hH x := by
  apply (A.orthogonalQuotientUnderlyingEquiv H hH).injective
  rw [AddEquiv.apply_symm_apply,
    A.orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk]

/-- The quadratic form on `H^⊥ / H` is represented by the original quadratic form. -/
@[simp]
theorem orthogonalQuotient_quadratic_mk (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    (A.orthogonalQuotient H hH).quadratic (A.orthogonalQuotientMk H hH x) =
      A.quadratic x.val :=
  quotientOfLeQuadraticRadical_quadratic_mk
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_quadraticRadical hH) x

/-- The pairing on `H^⊥ / H` is represented by the original polar pairing. -/
@[simp]
theorem orthogonalQuotient_pairing_mk (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (x y : A.toFiniteBilinearModule.orthogonalComplement H) :
    (A.orthogonalQuotient H hH).toFiniteBilinearModule.pairing
      (A.orthogonalQuotientMk H hH x) (A.orthogonalQuotientMk H hH y) =
      A.toFiniteBilinearModule.pairing x.val y.val :=
  quotientOfLeQuadraticRadical_pairing_mk
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_quadraticRadical hH) x y

/-- The quotient map from `H^⊥` is surjective. -/
theorem orthogonalQuotientMk_surjective (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    Function.Surjective (A.orthogonalQuotientMk H hH) :=
  quotientOfLeQuadraticRadicalMk_surjective
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_quadraticRadical hH)

/-- Every element of `H^⊥ / H` is the class of an element of `H^⊥`. -/
@[elab_as_elim]
theorem orthogonalQuotient_induction_on (H : AddSubgroup A) (hH : A.IsIsotropic H)
    {motive : A.orthogonalQuotient H hH → Prop} (q : A.orthogonalQuotient H hH)
    (mk : ∀ x : A.toFiniteBilinearModule.orthogonalComplement H,
      motive (A.orthogonalQuotientMk H hH x)) : motive q := by
  obtain ⟨x, rfl⟩ := A.orthogonalQuotientMk_surjective H hH q
  exact mk x

/-- An element of `H^⊥` has zero class in `H^⊥ / H` exactly when it lies in `H`. -/
@[simp]
theorem orthogonalQuotientMk_eq_zero_iff (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.orthogonalQuotientMk H hH x = 0 ↔ (x : A) ∈ H :=
  quotientOfLeQuadraticRadicalMk_eq_zero_iff
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_quadraticRadical hH) x

/-- Two elements of `H^⊥` have the same class in `H^⊥ / H` exactly when they differ by an element
of `H`. -/
@[simp]
theorem orthogonalQuotientMk_eq_iff (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (x y : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.orthogonalQuotientMk H hH x = A.orthogonalQuotientMk H hH y ↔ (x : A) - y ∈ H :=
  quotientOfLeQuadraticRadicalMk_eq_iff
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_quadraticRadical hH) x y

/-- Equal quadratic-isotropic subgroups induce the same orthogonal quotient, up to the canonical
isometry. -/
noncomputable def orthogonalQuotientCongr {H K : AddSubgroup A} (hH : A.IsIsotropic H)
    (h : H = K) :
    Isometry (A.orthogonalQuotient H hH) (A.orthogonalQuotient K (h ▸ hH)) := by
  subst h
  exact QuadraticMap.IsometryEquiv.refl _

/-- The canonical isometry between the orthogonal quotients along equal subgroups is the identity
on representatives. -/
@[simp]
theorem orthogonalQuotientCongr_orthogonalQuotientMk {H K : AddSubgroup A} (hH : A.IsIsotropic H)
    (h : H = K)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.orthogonalQuotientCongr hH h (A.orthogonalQuotientMk H hH x) =
      A.orthogonalQuotientMk K (h ▸ hH) ⟨x.val, h ▸ x.property⟩ := by
  subst h
  rfl

/-- **Nondegeneracy of the orthogonal quotient.** The quadratic module induced on `H^⊥ / H` is
nondegenerate exactly when `H` contains the radical of the polar bilinear module of `A`. -/
theorem isNondegenerate_orthogonalQuotient_iff (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).IsNondegenerate ↔ A.toFiniteBilinearModule.radical ≤ H := by
  rw [FiniteQuadraticModule.IsNondegenerate, A.orthogonalQuotient_toFiniteBilinearModule H hH]
  exact A.toFiniteBilinearModule.isNondegenerate_orthogonalQuotient_iff H

variable {A} in
/-- If `A` is nondegenerate, the quadratic module induced on `H^⊥ / H` is nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_orthogonalQuotient (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).IsNondegenerate :=
  (A.isNondegenerate_orthogonalQuotient_iff H hH).mpr (hA.radical_eq_bot ▸ bot_le)

variable {A} in
/-- For nondegenerate `A`, the order of `H^⊥ / H` multiplied by `|H|²` is `|A|`. -/
theorem IsNondegenerate.card_orthogonalQuotient_mul_card_sq (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    Nat.card (A.orthogonalQuotient H hH) * Nat.card H ^ 2 = Nat.card A := by
  simpa only [A.orthogonalQuotient_toFiniteBilinearModule H hH] using
    (FiniteBilinearModule.IsNondegenerate.card_orthogonalQuotient_mul_card_sq
      hA hH.toFiniteBilinearModule)

/-! ### Transport of an orthogonal quotient along an isometry -/

namespace Isometry

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}

/-- The additive transport on quadratic quotients induced by the bilinear isometry. -/
private noncomputable def orthogonalQuotientAddEquiv (f : Isometry A B)
    {H : AddSubgroup A} {K : AddSubgroup B} (hH : A.IsIsotropic H) (h : H.map f.toAddEquiv = K) :
    A.orthogonalQuotient H hH ≃+ B.orthogonalQuotient K (f.isIsotropic_of_map_eq hH h) :=
  ((A.orthogonalQuotientUnderlyingEquiv H hH).trans
    (f.toFiniteBilinearModule.orthogonalQuotientEquiv
      (by simpa only [toFiniteBilinearModule_toAddEquiv] using h)).toAddEquiv).trans
    (B.orthogonalQuotientUnderlyingEquiv K _).symm

private theorem orthogonalQuotientAddEquiv_mk (f : Isometry A B)
    {H : AddSubgroup A} {K : AddSubgroup B} (hH : A.IsIsotropic H) (h : H.map f.toAddEquiv = K)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    f.orthogonalQuotientAddEquiv hH h (A.orthogonalQuotientMk H hH x) =
      B.orthogonalQuotientMk K (f.isIsotropic_of_map_eq hH h)
        ⟨_, f.toFiniteBilinearModule.map_mem_orthogonalComplement_of_map_eq
          (by simpa only [toFiniteBilinearModule_toAddEquiv] using h) x.property⟩ := by
  have hb : H.map f.toFiniteBilinearModule.toAddEquiv = K := by
    simpa only [toFiniteBilinearModule_toAddEquiv] using h
  unfold orthogonalQuotientAddEquiv
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply,
    orthogonalQuotientUnderlyingEquiv_orthogonalQuotientMk]
  change (B.orthogonalQuotientUnderlyingEquiv K _).symm
    ((f.toFiniteBilinearModule.orthogonalQuotientEquiv hb)
      (A.toFiniteBilinearModule.orthogonalQuotientMk H x)) = _
  rw [FiniteBilinearModule.Isometry.orthogonalQuotientEquiv_orthogonalQuotientMk,
    orthogonalQuotientUnderlyingEquiv_symm_orthogonalQuotientMk]

/-- **Transport of an orthogonal quotient along an isometry.** An isometry `f : A ≅ B` of finite
quadratic modules carrying a quadratic-isotropic subgroup `H` of `A` onto `K` induces an isometry
`H⊥ / H ≅ K⊥ / K`. -/
noncomputable def orthogonalQuotientEquiv (f : Isometry A B) {H : AddSubgroup A}
    {K : AddSubgroup B} (hH : A.IsIsotropic H) (h : H.map f.toAddEquiv = K) :
    Isometry (A.orthogonalQuotient H hH)
      (B.orthogonalQuotient K (f.isIsotropic_of_map_eq hH h)) where
  toLinearEquiv := (f.orthogonalQuotientAddEquiv hH h).toIntLinearEquiv
  map_app' q := by
    induction q using orthogonalQuotient_induction_on with
    | mk x =>
      change (B.orthogonalQuotient K _).quadratic
        (f.orthogonalQuotientAddEquiv hH h (A.orthogonalQuotientMk H hH x)) = _
      rw [orthogonalQuotientAddEquiv_mk, B.orthogonalQuotient_quadratic_mk,
        A.orthogonalQuotient_quadratic_mk]
      change B.quadratic (f.toFiniteBilinearModule.toAddEquiv x.val) = _
      rw [toFiniteBilinearModule_toAddEquiv]
      exact f.map_app x.val

/-- **The representative formula for a transported orthogonal quotient.** The transported
isometry sends the class of `x ∈ H⊥` to the class of `f x ∈ K⊥`. -/
@[simp]
theorem orthogonalQuotientEquiv_orthogonalQuotientMk (f : Isometry A B)
    {H : AddSubgroup A} {K : AddSubgroup B} (hH : A.IsIsotropic H)
    (h : H.map f.toAddEquiv = K)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    f.orthogonalQuotientEquiv hH h (A.orthogonalQuotientMk H hH x) =
      B.orthogonalQuotientMk K (f.isIsotropic_of_map_eq hH h)
        ⟨f (x : A), by
          have hc := f.toFiniteBilinearModule.map_orthogonalComplement (H := H)
          rw [toFiniteBilinearModule_toAddEquiv, h] at hc
          rw [← hc]
          exact ⟨x.val, x.property, rfl⟩⟩ := by
  change f.orthogonalQuotientAddEquiv hH h (A.orthogonalQuotientMk H hH x) = _
  rw [orthogonalQuotientAddEquiv_mk]
  apply congrArg (B.orthogonalQuotientMk K _)
  exact Subtype.ext (congrArg (fun e : A ≃+ B => e x.val) f.toFiniteBilinearModule_toAddEquiv)

/-- **The inverse representative formula for a transported orthogonal quotient.** The inverse
transport sends the class of `y ∈ K⊥` to the class of `f.symm y ∈ H⊥`. -/
@[simp]
theorem orthogonalQuotientEquiv_symm_orthogonalQuotientMk (f : Isometry A B)
    {H : AddSubgroup A} {K : AddSubgroup B} (hH : A.IsIsotropic H)
    (h : H.map f.toAddEquiv = K)
    (y : B.toFiniteBilinearModule.orthogonalComplement K) :
    (f.orthogonalQuotientEquiv hH h).symm
        (B.orthogonalQuotientMk K (f.isIsotropic_of_map_eq hH h) y) =
      A.orthogonalQuotientMk H hH
        ⟨f.symm (y : B), by
          apply (AddSubgroup.mem_map_equiv (f := f.toAddEquiv) (K :=
            A.toFiniteBilinearModule.orthogonalComplement H) (x := (y : B))).mp
          have hcomp :
              (A.toFiniteBilinearModule.orthogonalComplement H).map f.toAddEquiv =
                B.toFiniteBilinearModule.orthogonalComplement (H.map f.toAddEquiv) := by
            simpa only [toFiniteBilinearModule_toAddEquiv] using
              f.toFiniteBilinearModule.map_orthogonalComplement (H := H)
          -- `mem_map_equiv` leaves the additive equivalence coerced through its monoid hom;
          -- normalize that coercion before rewriting with the subgroup equality.
          change (y : B) ∈
            (A.toFiniteBilinearModule.orthogonalComplement H).map f.toAddEquiv
          rw [hcomp, h]
          exact y.property⟩ := by
  refine (Equiv.symm_apply_eq
    (f.orthogonalQuotientEquiv hH h).toLinearEquiv.toEquiv).mpr ?_
  -- `Equiv.symm_apply_eq` exposes the `toEquiv` coercion; normalize it to the isometry coercion
  -- so the public forward representative formula applies.
  change B.orthogonalQuotientMk K (f.isIsotropic_of_map_eq hH h) y =
    f.orthogonalQuotientEquiv hH h
      (A.orthogonalQuotientMk H hH ⟨f.symm (y : B), _⟩)
  rw [orthogonalQuotientEquiv_orthogonalQuotientMk]
  congr 1
  exact Subtype.ext (f.apply_symm_apply (y : B)).symm

end Isometry

end TauCeti.FiniteQuadraticModule
