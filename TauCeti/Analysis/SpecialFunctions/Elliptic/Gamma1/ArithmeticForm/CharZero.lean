/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.CanonicalTateExpansion
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Cusps
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.WeakForm
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Arithmetic modular forms in characteristic zero

Let `N ≥ 1`. Over `ℂ`, taking analytic avatars is an isomorphism from the arithmetic modular forms
of weight `k` on `Γ₁(N)` to the modular forms (`TauCeti.arithmeticFormsEquivModularForm`), and from
the arithmetic cusp forms to the cusp forms (`TauCeti.arithmeticCuspFormsEquivCuspForm`). The
canonical Tate expansion becomes the `q`-expansion (`TauCeti.canonicalTateExpansion_complex`,
`TauCeti.canonicalTateExpansion_complex_eq_qExpansion`), also for forms over a field `K` with an
embedding into `ℂ` (`TauCeti.arithmeticForms.mapRingHom_canonicalTateExpansion_eq_qExpansion`,
`TauCeti.arithmeticCuspForms.mapRingHom_canonicalTateExpansion_eq_qExpansion`).

The spaces of arithmetic forms commute with extension of the base field
(`TauCeti.arithmeticForms.baseChangeEquiv`), and every field of characteristic zero contains `ℚ`,
as does `ℂ`. So statements over `ℂ` pass to every field `K` of characteristic zero:

* forms over `K` are determined by their canonical Tate expansions
  (`TauCeti.canonicalTateExpansion_injective`);
* the spaces of arithmetic modular forms and cusp forms over `K` have the finite dimensions of the
  spaces of modular forms and cusp forms on `Γ₁(N)` (`TauCeti.arithmeticForms.finite_of_charZero`,
  `TauCeti.arithmeticForms.finrank_eq_modularForm`, and the same for cusp forms);
* operators on arithmetic modular forms which are compatible with extension of the base field agree
  if they agree over `ℂ` (`TauCeti.arithmeticForms.end_eq_of_eq_complex`).

For a field `K` with an embedding into `ℂ`, a modular form or cusp form on `Γ₁(N)` is the avatar of
an arithmetic form over `K` exactly when its `q`-expansion at `i∞` has coefficients in `K`
(`TauCeti.exists_arithmeticForm_iff_qExpansion_coeff_mem`,
`TauCeti.exists_arithmeticCuspForm_iff_qExpansion_coeff_mem`).

The fields `K` are in `Type`, as is `ℂ`, because a form over `K` is a rule on marked curves over the
`K`-algebras in the universe of `K`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.6.
-/

public section

open UpperHalfPlane CongruenceSubgroup CategoryTheory
open TauCeti.UpperHalfPlane TauCeti.LaurentSeries TauCeti.weakArithmeticForms
open scoped MatrixGroups LaurentSeries ModularForm

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

/-! ### The canonical Tate expansion -/

/-- **Over `ℂ`, the canonical Tate expansion is the `q`-expansion of the avatar.** -/
theorem canonicalTateExpansion_complex (f : weakArithmeticForms ℂ N k) :
    canonicalTateExpansion ℂ N k f = laurentQExpansion 1 (analyticAvatar k f.val) := by
  rw [(mem_weakArithmeticForms.mp f.property).laurentQExpansion_analyticAvatar,
    ← mapRingHom_canonicalTateExpansion]
  ext n
  simp

/-- If the avatar of a weak form over `ℂ` is the modular form or cusp form `F`, then the canonical
Tate expansion is the `q`-expansion of `F`, as a power series. -/
theorem canonicalTateExpansion_complex_eq_qExpansion {G : Type*} [FunLike G ℍ ℂ]
    [ModularFormClass G ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k]
    {f : weakArithmeticForms ℂ N k} {F : G} (hF : analyticAvatar k f.val = F) :
    canonicalTateExpansion ℂ N k f = (qExpansion 1 F : ℂ⸨X⸩) := by
  rw [canonicalTateExpansion_complex, hF, laurentQExpansion_of_analyticAt
    (ModularFormClass.analyticAt_cuspFunction_zero F one_pos (one_mem_strictPeriods_Gamma1_map N))]

/-- Weak arithmetic modular forms over `ℂ` with the same canonical Tate expansion have the same
avatar. -/
private theorem analyticAvatar_eq_of_canonicalTateExpansion_eq {f g : weakArithmeticForms ℂ N k}
    (h : canonicalTateExpansion ℂ N k f = canonicalTateExpansion ℂ N k g) :
    analyticAvatar k f.val = analyticAvatar k g.val := by
  have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  -- under `q = X ^ N`, the expansion of the avatar in `exp (2 π i z / N)` is the canonical one
  have hexp (f : weakArithmeticForms ℂ N k) : laurentQExpansion N (analyticAvatar k f.val) =
      _root_.LaurentSeries.expand ℂ N.toPNat' (HahnSeries.mapRingHom (algebraMap ℂ ℂ)
        (canonicalTateExpansion ℂ N k f)) := by
    have hf := mem_weakArithmeticForms.mp f.property
    rw [mapRingHom_canonicalTateExpansion hζ, hf.expand_apply_canonicalTateMarkedCurveOfRoot,
      ← hf.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve, SlashAction.slash_one]
  have hw (f : weakArithmeticForms ℂ N k) : IsWeakForm (Gamma N) k (analyticAvatar k f.val) :=
    (mem_weakArithmeticForms.mp f.property).isWeakForm_analyticAvatar.mono (Gamma_le_Gamma1 N)
  exact (hw f).eq_of_laurentQExpansion_eq (hw g) (by rw [hexp, hexp, h])

/-- **The `q`-expansion principle in characteristic zero**: weak arithmetic modular forms of weight
`k` on `Γ₁(N)` over a field of characteristic zero are determined by their canonical Tate
expansions. -/
theorem canonicalTateExpansion_injective (K : Type) [Field K] [CharZero K] :
    Function.Injective (canonicalTateExpansion K N k) := by
  have h : Function.Injective (canonicalTateExpansion ℂ N k) := fun f g hfg ↦
    Subtype.ext ((mem_weakArithmeticForms.mp f.property).eq_of_analyticAvatar_eq
      (mem_weakArithmeticForms.mp g.property) (analyticAvatar_eq_of_canonicalTateExpansion_eq hfg))
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  exact (canonicalTateExpansion_injective_iff ℚ N k K).mpr
    ((canonicalTateExpansion_injective_iff ℚ N k ℂ).mp h)

/-! ### Comparison with modular forms and cusp forms -/

section Avatar

variable {G : Type*} [FunLike G ℍ ℂ] [AddCommGroup G] [Module ℂ G] [IsAddApply G]
  [IsSMulApply ℂ G] {P : Submodule ℂ (∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A)}

/-- Taking analytic avatars, as a linear map from a space `P` of weak arithmetic modular forms to a
space `G` of functions on the upper half plane which contains the avatars of the forms in `P`. -/
private noncomputable def avatarHom (hP : P ≤ weakArithmeticForms ℂ N k)
    (h : ∀ f : P, ∃ F : G, ⇑F = analyticAvatar k f.val) : P →ₗ[ℂ] G :=
  LinearMap.codRestrictOfInjective
    ((weakFormCarrier (Gamma1 N) k).subtype ∘ₗ (analyticAvatarEquiv N k).toLinearMap ∘ₗ
      Submodule.inclusion hP)
    (FunLike.coeLinearMap ℂ G)
    (by rw [FunLike.coe_coeLinearMap]; exact DFunLike.coe_injective) fun f ↦ by simpa using h f

private theorem coe_avatarHom_apply (hP : P ≤ weakArithmeticForms ℂ N k)
    (h : ∀ f : P, ∃ F : G, ⇑F = analyticAvatar k f.val) (f : P) :
    ⇑(avatarHom hP h f) = analyticAvatar k f.val := by
  rw [← FunLike.coeLinearMap_apply (R := ℂ), avatarHom, LinearMap.codRestrictOfInjective_comp_apply]
  simp

/-- Taking analytic avatars is an isomorphism from a space `P` of weak arithmetic modular forms to a
space `G` of functions on the upper half plane, if the avatars of the forms in `P` are the functions
in `G`. -/
private noncomputable def avatarEquiv (hP : P ≤ weakArithmeticForms ℂ N k)
    (h : ∀ f : P, ∃ F : G, ⇑F = analyticAvatar k f.val)
    (h' : ∀ F : G, ∃ f : P, analyticAvatar k f.val = F) : P ≃ₗ[ℂ] G :=
  .ofBijective (avatarHom hP h)
    ⟨fun f g hfg ↦ Subtype.ext <|
        (mem_weakArithmeticForms.mp (hP f.property)).eq_of_analyticAvatar_eq
          (mem_weakArithmeticForms.mp (hP g.property)) <| by
            rw [← coe_avatarHom_apply hP h, hfg, coe_avatarHom_apply],
      fun F ↦ (h' F).imp fun f hf ↦ DFunLike.coe_injective ((coe_avatarHom_apply hP h f).trans hf)⟩

private theorem coe_avatarEquiv_apply (hP : P ≤ weakArithmeticForms ℂ N k)
    (h : ∀ f : P, ∃ F : G, ⇑F = analyticAvatar k f.val)
    (h' : ∀ F : G, ∃ f : P, analyticAvatar k f.val = F) (f : P) :
    ⇑(avatarEquiv hP h h' f) = analyticAvatar k f.val :=
  coe_avatarHom_apply hP h f

end Avatar

private theorem exists_modularForm_coe_eq (f : arithmeticForms ℂ N k) :
    ∃ F : ModularForm (Gamma1 N) k, ⇑F = analyticAvatar k f.val :=
  have hf := mem_arithmeticForms.mp f.property
  hf.toIsWeakArithmeticForm.isArithmeticForm_iff_exists_modularForm.mp hf

private theorem exists_arithmeticForm_analyticAvatar_eq_modularForm (F : ModularForm (Gamma1 N) k) :
    ∃ f : arithmeticForms ℂ N k, analyticAvatar k f.val = F :=
  have ⟨f, hf, hfF⟩ := (ModularFormClass.isWeakForm F).exists_analyticAvatar_eq
  have hf' := hf.isArithmeticForm_iff_exists_modularForm.mpr ⟨F, hfF.symm⟩
  ⟨⟨f, mem_arithmeticForms.mpr hf'⟩, hfF⟩

variable (N) in
/-- **Arithmetic modular forms over `ℂ` are modular forms**: taking analytic avatars is an
isomorphism from the arithmetic modular forms of weight `k` on `Γ₁(N)` over `ℂ` to the modular forms
of weight `k` for `Γ₁(N)`. -/
noncomputable def arithmeticFormsEquivModularForm (k : ℤ) :
    arithmeticForms ℂ N k ≃ₗ[ℂ] ModularForm (Gamma1 N) k :=
  avatarEquiv arithmeticForms_le_weakArithmeticForms exists_modularForm_coe_eq
    exists_arithmeticForm_analyticAvatar_eq_modularForm

/-- The modular form attached to an arithmetic modular form `f` is the avatar of `f`. -/
@[simp]
theorem coe_arithmeticFormsEquivModularForm_apply (f : arithmeticForms ℂ N k) :
    ⇑(arithmeticFormsEquivModularForm N k f) = analyticAvatar k f.val :=
  coe_avatarEquiv_apply _ _ _ f

/-- The avatar of the arithmetic modular form attached to a modular form `F` is `F`. -/
@[simp]
theorem analyticAvatar_arithmeticFormsEquivModularForm_symm
    (F : ModularForm (Gamma1 N) k) :
    analyticAvatar k ((arithmeticFormsEquivModularForm N k).symm F).val = F := by
  rw [← coe_arithmeticFormsEquivModularForm_apply, LinearEquiv.apply_symm_apply]

private theorem exists_cuspForm_coe_eq (f : arithmeticCuspForms ℂ N k) :
    ∃ F : CuspForm (Gamma1 N) k, ⇑F = analyticAvatar k f.val :=
  have hf := mem_arithmeticCuspForms.mp f.property
  hf.toIsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm.mp hf

private theorem exists_arithmeticCuspForm_analyticAvatar_eq_cuspForm (F : CuspForm (Gamma1 N) k) :
    ∃ f : arithmeticCuspForms ℂ N k, analyticAvatar k f.val = F :=
  have ⟨f, hf, hfF⟩ := (ModularFormClass.isWeakForm F).exists_analyticAvatar_eq
  have hf' := hf.isArithmeticCuspForm_iff_exists_cuspForm.mpr ⟨F, hfF.symm⟩
  ⟨⟨f, mem_arithmeticCuspForms.mpr hf'⟩, hfF⟩

variable (N) in
/-- **Arithmetic cusp forms over `ℂ` are cusp forms**: taking analytic avatars is an isomorphism
from the arithmetic cusp forms of weight `k` on `Γ₁(N)` over `ℂ` to the cusp forms of weight `k` for
`Γ₁(N)`. -/
noncomputable def arithmeticCuspFormsEquivCuspForm (k : ℤ) :
    arithmeticCuspForms ℂ N k ≃ₗ[ℂ] CuspForm (Gamma1 N) k :=
  avatarEquiv arithmeticCuspForms_le_weakArithmeticForms exists_cuspForm_coe_eq
    exists_arithmeticCuspForm_analyticAvatar_eq_cuspForm

/-- The cusp form attached to an arithmetic cusp form `f` is the avatar of `f`. -/
@[simp]
theorem coe_arithmeticCuspFormsEquivCuspForm_apply (f : arithmeticCuspForms ℂ N k) :
    ⇑(arithmeticCuspFormsEquivCuspForm N k f) = analyticAvatar k f.val :=
  coe_avatarEquiv_apply _ _ _ f

/-- The avatar of the arithmetic cusp form attached to a cusp form `F` is `F`. -/
@[simp]
theorem analyticAvatar_arithmeticCuspFormsEquivCuspForm_symm
    (F : CuspForm (Gamma1 N) k) :
    analyticAvatar k ((arithmeticCuspFormsEquivCuspForm N k).symm F).val = F := by
  rw [← coe_arithmeticCuspFormsEquivCuspForm_apply, LinearEquiv.apply_symm_apply]

/-! ### The canonical Tate expansion and the `q`-expansion -/

/-- The coefficients of the canonical Tate expansion of an arithmetic modular form over `ℂ` are
those of the `q`-expansion of the attached modular form, and zero in negative degrees. -/
theorem arithmeticForms.coeff_canonicalTateExpansion_complex (f : arithmeticForms ℂ N k) (m : ℤ) :
    (canonicalTateExpansion ℂ N k
      (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f)).coeff m =
        if m < 0 then 0 else
          (qExpansion 1 (arithmeticFormsEquivModularForm N k f)).coeff m.natAbs := by
  rw [canonicalTateExpansion_complex_eq_qExpansion (f := Submodule.inclusion _ f)
    (coe_arithmeticFormsEquivModularForm_apply f).symm, PowerSeries.coeff_coe]

section QExpansion

variable {K : Type} [Field K] [NeZero (N : K)] [Algebra K ℂ]

/-- **The canonical Tate expansion of an arithmetic modular form is a `q`-expansion**: for a field
`K` with an embedding into `ℂ`, the canonical Tate expansion of an arithmetic modular form over `K`
maps to the `q`-expansion of the attached modular form. -/
theorem arithmeticForms.mapRingHom_canonicalTateExpansion_eq_qExpansion
    (f : arithmeticForms K N k) :
    HahnSeries.mapRingHom (algebraMap K ℂ) (canonicalTateExpansion K N k
      (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f)) =
        (qExpansion 1 (arithmeticFormsEquivModularForm N k (extendScalars ℂ k f)) : ℂ⸨X⸩) := by
  rw [← laurentQExpansion_of_analyticAt (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos
    (one_mem_strictPeriods_Gamma1_map N)), ← canonicalTateExpansion_extendScalars,
    canonicalTateExpansion_complex]
  simp

/-- **The canonical Tate expansion of an arithmetic cusp form is a `q`-expansion**: for a field `K`
with an embedding into `ℂ`, the canonical Tate expansion of an arithmetic cusp form over `K` maps to
the `q`-expansion of the attached cusp form. -/
theorem arithmeticCuspForms.mapRingHom_canonicalTateExpansion_eq_qExpansion
    (f : arithmeticCuspForms K N k) :
    HahnSeries.mapRingHom (algebraMap K ℂ) (canonicalTateExpansion K N k
      (Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms f)) =
        (qExpansion 1 (arithmeticCuspFormsEquivCuspForm N k (extendScalars ℂ k f)) : ℂ⸨X⸩) := by
  rw [← laurentQExpansion_of_analyticAt (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos
    (one_mem_strictPeriods_Gamma1_map N)), ← canonicalTateExpansion_extendScalars,
    canonicalTateExpansion_complex]
  simp

end QExpansion

/-! ### Operators -/

/-- **Identities of operators may be checked over `ℂ`.** Two families of endomorphisms of the
arithmetic modular forms, both compatible with extension of the base field from `ℚ`, agree over
every field of characteristic zero if they agree over `ℂ`, that is, on the attached modular
forms. -/
theorem arithmeticForms.end_eq_of_eq_complex
    {S T : ∀ (K : Type) [Field K] [CharZero K], Module.End K (arithmeticForms K N k)} {K : Type}
    [Field K] [CharZero K]
    (hS : ∀ (K : Type) [Field K] [CharZero K] (f : arithmeticForms ℚ N k),
      arithmeticForms.extendScalars K k (S ℚ f) = S K (arithmeticForms.extendScalars K k f))
    (hT : ∀ (K : Type) [Field K] [CharZero K] (f : arithmeticForms ℚ N k),
      arithmeticForms.extendScalars K k (T ℚ f) = T K (arithmeticForms.extendScalars K k f))
    (h : ∀ f, arithmeticFormsEquivModularForm N k (S ℂ f) =
      arithmeticFormsEquivModularForm N k (T ℂ f)) : S K = T K := by
  ext1 f
  induction f using arithmeticForms.extendScalars_induction (K' := K) (N := N) ℚ with
  | extendScalars f =>
    rw [← hS, ← hT, arithmeticForms.extendScalars_injective ℂ (((hS ℂ f).trans
      ((arithmeticFormsEquivModularForm N k).injective (h _))).trans (hT ℂ f).symm)]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | smul a f hf => rw [map_smul, map_smul, hf]

/-! ### Dimensions -/

section Dimension

variable (K : Type) [Field K] [CharZero K]

/-- The space of arithmetic modular forms of weight `k` on `Γ₁(N)` over a field of characteristic
zero is finite dimensional. -/
instance arithmeticForms.finite_of_charZero : Module.Finite K (arithmeticForms K N k) := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  rw [arithmeticForms.finite_iff ℚ N k K, ← arithmeticForms.finite_iff ℚ N k ℂ]
  exact .equiv (arithmeticFormsEquivModularForm N k).symm

/-- The space of arithmetic modular forms of weight `k` on `Γ₁(N)` over a field of characteristic
zero has the dimension of the space of modular forms of weight `k` for `Γ₁(N)`. -/
theorem arithmeticForms.finrank_eq_modularForm :
    Module.finrank K (arithmeticForms K N k) = Module.finrank ℂ (ModularForm (Gamma1 N) k) := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  rw [arithmeticForms.finrank_eq ℚ N k K, ← arithmeticForms.finrank_eq ℚ N k ℂ,
    (arithmeticFormsEquivModularForm N k).finrank_eq]

/-- The space of arithmetic cusp forms of weight `k` on `Γ₁(N)` over a field of characteristic zero
is finite dimensional. -/
instance arithmeticCuspForms.finite_of_charZero : Module.Finite K (arithmeticCuspForms K N k) := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  rw [arithmeticCuspForms.finite_iff ℚ N k K, ← arithmeticCuspForms.finite_iff ℚ N k ℂ]
  exact .equiv (arithmeticCuspFormsEquivCuspForm N k).symm

/-- The space of arithmetic cusp forms of weight `k` on `Γ₁(N)` over a field of characteristic zero
has the dimension of the space of cusp forms of weight `k` for `Γ₁(N)`. -/
theorem arithmeticCuspForms.finrank_eq_cuspForm :
    Module.finrank K (arithmeticCuspForms K N k) = Module.finrank ℂ (CuspForm (Gamma1 N) k) := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  rw [arithmeticCuspForms.finrank_eq ℚ N k K, ← arithmeticCuspForms.finrank_eq ℚ N k ℂ,
    (arithmeticCuspFormsEquivCuspForm N k).finrank_eq]

end Dimension

/-! ### Rationality of `q`-expansions -/

section Rationality

variable (K : Type) [Field K] [CharZero K] [Algebra K ℂ]

omit [CharZero K] in
/-- Let `P'` be a space of weak forms over `ℂ`, identified by avatars with a space `G` of modular
forms, and `P` a space of rules over `K` whose extensions of scalars lie in `P'`. If the canonical
Tate expansion detects the forms in `P'` which come from `P`, as in `h`, then a form in `G` is the
avatar of one in `P` if and only if its `q`-expansion has coefficients in `K`. -/
private theorem exists_analyticAvatar_iff_qExpansion_coeff_mem {G : Type*} [FunLike G ℍ ℂ]
    [ModularFormClass G ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k]
    {P : Submodule K (∀ A : CommAlgCat.{0} K, MuMarkedWeierstrassCurve A N → A)}
    {P' : Submodule ℂ (∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A)}
    (hP' : P' ≤ weakArithmeticForms ℂ N k) {e : P → P'}
    (he : ∀ f, (e f).val = extendScalarsRule ℂ f.val) (a : P' ≃ G)
    (ha : ∀ f, ⇑(a f) = analyticAvatar k f.val)
    (h : ∀ g : P', g ∈ Set.range e ↔ ∀ n, (canonicalTateExpansion ℂ N k
      ⟨g.val, hP' g.property⟩).coeff n ∈ Set.range (algebraMap K ℂ)) (F : G) :
    (∃ f : P, analyticAvatar k (extendScalarsRule ℂ f.val) = F) ↔
      ∀ n, (qExpansion 1 F).coeff n ∈ Set.range (algebraMap K ℂ) := by
  have hF : analyticAvatar k (a.symm F).val = F := by rw [← ha, a.apply_symm_apply]
  have h' := h (a.symm F)
  simp only [← RingHom.coe_range, SetLike.mem_coe] at h'
  -- the Laurent and the power series expansion have coefficients in `K` together
  rw [← LaurentSeries.mem_coeffSubring, canonicalTateExpansion_complex_eq_qExpansion
    (f := ⟨_, hP' (a.symm F).property⟩) hF, LaurentSeries.coe_mem_coeffSubring] at h'
  simp only [← RingHom.coe_range, SetLike.mem_coe]
  rw [← h']
  refine exists_congr fun f ↦ ?_
  rw [Equiv.eq_symm_apply, ← he, ← ha, DFunLike.coe_fn_eq]

/-- **Rationality of modular forms is read off from the `q`-expansion.** Let `K` be a field with an
embedding into `ℂ`. A modular form of weight `k` for `Γ₁(N)` is the avatar of an arithmetic modular
form over `K` if and only if the coefficients of its `q`-expansion at `i∞` lie in `K`. -/
theorem exists_arithmeticForm_iff_qExpansion_coeff_mem (F : ModularForm (Gamma1 N) k) :
    (∃ f : arithmeticForms K N k, analyticAvatar k (extendScalarsRule ℂ f.val) = F) ↔
      ∀ n, (qExpansion 1 F).coeff n ∈ Set.range (algebraMap K ℂ) :=
  exists_analyticAvatar_iff_qExpansion_coeff_mem K arithmeticForms_le_weakArithmeticForms
    (arithmeticForms.coe_extendScalars ℂ) (arithmeticFormsEquivModularForm N k).toEquiv
    coe_arithmeticFormsEquivModularForm_apply
    (arithmeticForms.mem_range_extendScalars_iff_coeff (canonicalTateExpansion_injective K)) F

/-- **Rationality of cusp forms is read off from the `q`-expansion.** Let `K` be a field with an
embedding into `ℂ`. A cusp form of weight `k` for `Γ₁(N)` is the avatar of an arithmetic cusp form
over `K` if and only if its `q`-expansion at `i∞` has coefficients in `K`. -/
theorem exists_arithmeticCuspForm_iff_qExpansion_coeff_mem (F : CuspForm (Gamma1 N) k) :
    (∃ f : arithmeticCuspForms K N k, analyticAvatar k (extendScalarsRule ℂ f.val) = F) ↔
      ∀ n, (qExpansion 1 F).coeff n ∈ Set.range (algebraMap K ℂ) :=
  exists_analyticAvatar_iff_qExpansion_coeff_mem K arithmeticCuspForms_le_weakArithmeticForms
    (arithmeticCuspForms.coe_extendScalars ℂ) (arithmeticCuspFormsEquivCuspForm N k).toEquiv
    coe_arithmeticCuspFormsEquivCuspForm_apply
    (arithmeticCuspForms.mem_range_extendScalars_iff_coeff
      (canonicalTateExpansion_injective K)) F

end Rationality

end TauCeti
