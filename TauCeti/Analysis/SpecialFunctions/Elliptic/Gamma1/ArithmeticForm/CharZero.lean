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

Let `N ≥ 4`. Over `ℂ`, taking analytic avatars is an isomorphism from the arithmetic modular forms
of weight `k` on `Γ₁(N)` to the modular forms (`TauCeti.arithmeticFormsEquivModularForm`), and from
the arithmetic cusp forms to the cusp forms (`TauCeti.arithmeticCuspFormsEquivCuspForm`). The
canonical Tate expansion becomes the `q`-expansion (`TauCeti.canonicalTateExpansion_complex`).

The spaces of arithmetic forms commute with extension of the base field
(`TauCeti.arithmeticForms.baseChangeEquiv`), and every field of characteristic zero contains `ℚ`,
as does `ℂ`. So statements over `ℂ` pass to every field `K` of characteristic zero:

* forms over `K` are determined by their canonical Tate expansions
  (`TauCeti.canonicalTateExpansion_injective`);
* the spaces of arithmetic modular forms and cusp forms over `K` have the finite dimensions of the
  spaces of modular forms and cusp forms on `Γ₁(N)` (`TauCeti.arithmeticForms.finite_of_charZero`,
  `TauCeti.arithmeticForms.finrank_eq_modularForm`, and the same for cusp forms).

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

/-- **The `q`-expansion principle in characteristic zero**: for `N ≥ 4`, weak arithmetic modular
forms of weight `k` on `Γ₁(N)` over a field of characteristic zero are determined by their canonical
Tate expansions. -/
theorem canonicalTateExpansion_injective (hN : 4 ≤ N) (K : Type) [Field K] [CharZero K] :
    Function.Injective (canonicalTateExpansion K N k) := by
  have h : Function.Injective (canonicalTateExpansion ℂ N k) := fun f g hfg ↦
    Subtype.ext ((mem_weakArithmeticForms.mp f.property).eq_of_analyticAvatar_eq hN
      (mem_weakArithmeticForms.mp g.property) (analyticAvatar_eq_of_canonicalTateExpansion_eq hfg))
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  exact (canonicalTateExpansion_injective_iff ℚ N k K).mpr
    ((canonicalTateExpansion_injective_iff ℚ N k ℂ).mp h)

/-! ### Comparison with modular forms and cusp forms -/

section Avatar

variable {G : Type*} [FunLike G ℍ ℂ] [AddCommGroup G] [Module ℂ G] [IsAddApply G]
  [IsSMulApply ℂ G] {P : Submodule ℂ (∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A)}

/-- Taking analytic avatars is an isomorphism from a space `P` of weak arithmetic modular forms to a
space `G` of functions on the upper half plane, if the avatars of the forms in `P` are the functions
in `G`. -/
private noncomputable def avatarEquiv (hN : 4 ≤ N) (hP : P ≤ weakArithmeticForms ℂ N k)
    (h : ∀ f : P, ∃ F : G, ⇑F = analyticAvatar k f.val)
    (h' : ∀ F : G, ∃ f : P, analyticAvatar k f.val = F) : P ≃ₗ[ℂ] G :=
  .ofBijective
    { toFun := fun f ↦ (h f).choose
      map_add' := fun f g ↦ DFunLike.coe_injective <| by
        rw [(h _).choose_spec, FunLike.coe_add, (h f).choose_spec, (h g).choose_spec,
          Submodule.coe_add, analyticAvatar_add]
      map_smul' := fun a f ↦ DFunLike.coe_injective <| by
        rw [(h _).choose_spec, RingHom.id_apply, FunLike.coe_smul, (h f).choose_spec,
          SetLike.val_smul, analyticAvatar_smul] }
    ⟨fun f g hfg ↦ Subtype.ext <|
        (mem_weakArithmeticForms.mp (hP f.property)).eq_of_analyticAvatar_eq hN
          (mem_weakArithmeticForms.mp (hP g.property)) <|
            (h f).choose_spec.symm.trans ((congrArg _ hfg).trans (h g).choose_spec),
      fun F ↦ (h' F).imp fun _ hf ↦ DFunLike.coe_injective ((h _).choose_spec.trans hf)⟩

private theorem coe_avatarEquiv_apply (hN : 4 ≤ N) (hP : P ≤ weakArithmeticForms ℂ N k)
    (h : ∀ f : P, ∃ F : G, ⇑F = analyticAvatar k f.val)
    (h' : ∀ F : G, ∃ f : P, analyticAvatar k f.val = F) (f : P) :
    ⇑(avatarEquiv hN hP h h' f) = analyticAvatar k f.val :=
  (h f).choose_spec

end Avatar

private theorem exists_modularForm_coe_eq (f : arithmeticForms ℂ N k) :
    ∃ F : ModularForm (Gamma1 N) k, ⇑F = analyticAvatar k f.val :=
  have hf := mem_arithmeticForms.mp f.property
  hf.toIsWeakArithmeticForm.isArithmeticForm_iff_exists_modularForm.mp hf

private theorem exists_arithmeticForm_analyticAvatar_eq_modularForm (hN : 4 ≤ N)
    (F : ModularForm (Gamma1 N) k) :
    ∃ f : arithmeticForms ℂ N k, analyticAvatar k f.val = F :=
  have ⟨f, hf, hfF⟩ := (ModularFormClass.isWeakForm F).exists_analyticAvatar_eq hN
  have hf' := hf.isArithmeticForm_iff_exists_modularForm.mpr ⟨F, hfF.symm⟩
  ⟨⟨f, mem_arithmeticForms.mpr hf'⟩, hfF⟩

/-- **Arithmetic modular forms over `ℂ` are modular forms**: for `N ≥ 4`, taking analytic avatars is
an isomorphism from the arithmetic modular forms of weight `k` on `Γ₁(N)` over `ℂ` to the modular
forms of weight `k` for `Γ₁(N)`. -/
noncomputable def arithmeticFormsEquivModularForm (hN : 4 ≤ N) (k : ℤ) :
    arithmeticForms ℂ N k ≃ₗ[ℂ] ModularForm (Gamma1 N) k :=
  avatarEquiv hN arithmeticForms_le_weakArithmeticForms exists_modularForm_coe_eq
    (exists_arithmeticForm_analyticAvatar_eq_modularForm hN)

/-- The modular form attached to an arithmetic modular form `f` is the avatar of `f`. -/
@[simp]
theorem coe_arithmeticFormsEquivModularForm_apply (hN : 4 ≤ N) (f : arithmeticForms ℂ N k) :
    ⇑(arithmeticFormsEquivModularForm hN k f) = analyticAvatar k f.val :=
  coe_avatarEquiv_apply hN _ _ _ f

/-- The avatar of the arithmetic modular form attached to a modular form `F` is `F`. -/
@[simp]
theorem analyticAvatar_arithmeticFormsEquivModularForm_symm (hN : 4 ≤ N)
    (F : ModularForm (Gamma1 N) k) :
    analyticAvatar k ((arithmeticFormsEquivModularForm hN k).symm F).val = F := by
  rw [← coe_arithmeticFormsEquivModularForm_apply hN, LinearEquiv.apply_symm_apply]

private theorem exists_cuspForm_coe_eq (f : arithmeticCuspForms ℂ N k) :
    ∃ F : CuspForm (Gamma1 N) k, ⇑F = analyticAvatar k f.val :=
  have hf := mem_arithmeticCuspForms.mp f.property
  hf.toIsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm.mp hf

private theorem exists_arithmeticCuspForm_analyticAvatar_eq_cuspForm (hN : 4 ≤ N)
    (F : CuspForm (Gamma1 N) k) :
    ∃ f : arithmeticCuspForms ℂ N k, analyticAvatar k f.val = F :=
  have ⟨f, hf, hfF⟩ := (ModularFormClass.isWeakForm F).exists_analyticAvatar_eq hN
  have hf' := hf.isArithmeticCuspForm_iff_exists_cuspForm.mpr ⟨F, hfF.symm⟩
  ⟨⟨f, mem_arithmeticCuspForms.mpr hf'⟩, hfF⟩

/-- **Arithmetic cusp forms over `ℂ` are cusp forms**: for `N ≥ 4`, taking analytic avatars is an
isomorphism from the arithmetic cusp forms of weight `k` on `Γ₁(N)` over `ℂ` to the cusp forms of
weight `k` for `Γ₁(N)`. -/
noncomputable def arithmeticCuspFormsEquivCuspForm (hN : 4 ≤ N) (k : ℤ) :
    arithmeticCuspForms ℂ N k ≃ₗ[ℂ] CuspForm (Gamma1 N) k :=
  avatarEquiv hN arithmeticCuspForms_le_weakArithmeticForms exists_cuspForm_coe_eq
    (exists_arithmeticCuspForm_analyticAvatar_eq_cuspForm hN)

/-- The cusp form attached to an arithmetic cusp form `f` is the avatar of `f`. -/
@[simp]
theorem coe_arithmeticCuspFormsEquivCuspForm_apply (hN : 4 ≤ N) (f : arithmeticCuspForms ℂ N k) :
    ⇑(arithmeticCuspFormsEquivCuspForm hN k f) = analyticAvatar k f.val :=
  coe_avatarEquiv_apply hN _ _ _ f

/-- The avatar of the arithmetic cusp form attached to a cusp form `F` is `F`. -/
@[simp]
theorem analyticAvatar_arithmeticCuspFormsEquivCuspForm_symm (hN : 4 ≤ N)
    (F : CuspForm (Gamma1 N) k) :
    analyticAvatar k ((arithmeticCuspFormsEquivCuspForm hN k).symm F).val = F := by
  rw [← coe_arithmeticCuspFormsEquivCuspForm_apply hN, LinearEquiv.apply_symm_apply]

/-! ### Dimensions -/

section Dimension

variable (hN : 4 ≤ N) (K : Type) [Field K] [CharZero K]

include hN

/-- For `N ≥ 4`, the space of arithmetic modular forms of weight `k` on `Γ₁(N)` over a field of
characteristic zero is finite dimensional. -/
theorem arithmeticForms.finite_of_charZero : Module.Finite K (arithmeticForms K N k) := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  rw [arithmeticForms.finite_iff ℚ N k K, ← arithmeticForms.finite_iff ℚ N k ℂ]
  exact .equiv (arithmeticFormsEquivModularForm hN k).symm

/-- For `N ≥ 4`, the space of arithmetic modular forms of weight `k` on `Γ₁(N)` over a field of
characteristic zero has the dimension of the space of modular forms of weight `k` for `Γ₁(N)`. -/
theorem arithmeticForms.finrank_eq_modularForm :
    Module.finrank K (arithmeticForms K N k) = Module.finrank ℂ (ModularForm (Gamma1 N) k) := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  rw [arithmeticForms.finrank_eq ℚ N k K, ← arithmeticForms.finrank_eq ℚ N k ℂ,
    (arithmeticFormsEquivModularForm hN k).finrank_eq]

/-- For `N ≥ 4`, the space of arithmetic cusp forms of weight `k` on `Γ₁(N)` over a field of
characteristic zero is finite dimensional. -/
theorem arithmeticCuspForms.finite_of_charZero : Module.Finite K (arithmeticCuspForms K N k) := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  rw [arithmeticCuspForms.finite_iff ℚ N k K, ← arithmeticCuspForms.finite_iff ℚ N k ℂ]
  exact .equiv (arithmeticCuspFormsEquivCuspForm hN k).symm

/-- For `N ≥ 4`, the space of arithmetic cusp forms of weight `k` on `Γ₁(N)` over a field of
characteristic zero has the dimension of the space of cusp forms of weight `k` for `Γ₁(N)`. -/
theorem arithmeticCuspForms.finrank_eq_cuspForm :
    Module.finrank K (arithmeticCuspForms K N k) = Module.finrank ℂ (CuspForm (Gamma1 N) k) := by
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  rw [arithmeticCuspForms.finrank_eq ℚ N k K, ← arithmeticCuspForms.finrank_eq ℚ N k ℂ,
    (arithmeticCuspFormsEquivCuspForm hN k).finrank_eq]

end Dimension

/-! ### Rationality of `q`-expansions -/

section Rationality

variable (hN : 4 ≤ N) (K : Type) [Field K] [CharZero K] [Algebra K ℂ]

omit [CharZero K] [NeZero N] in
/-- The Laurent `q`-expansion of a modular form has coefficients in `K` exactly when its
`q`-expansion has. -/
private theorem laurentQExpansion_coeff_mem_iff {G : Type*} [FunLike G ℍ ℂ]
    [ModularFormClass G ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k] (F : G) :
    (∀ n, (laurentQExpansion 1 F).coeff n ∈ Set.range (algebraMap K ℂ)) ↔
      ∀ n, (qExpansion 1 F).coeff n ∈ Set.range (algebraMap K ℂ) := by
  rw [laurentQExpansion_of_analyticAt (ModularFormClass.analyticAt_cuspFunction_zero F one_pos
    (one_mem_strictPeriods_Gamma1_map N))]
  simp only [PowerSeries.coeff_coe]
  refine ⟨fun h n ↦ by simpa [(Int.natCast_nonneg n).not_gt] using h n, fun h n ↦ ?_⟩
  split_ifs
  · exact ⟨0, map_zero _⟩
  · exact h _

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
  have h' := h (a.symm F)
  rw [canonicalTateExpansion_complex, ← ha, a.apply_symm_apply,
    laurentQExpansion_coeff_mem_iff] at h'
  rw [← h']
  refine exists_congr fun f ↦ ?_
  rw [Equiv.eq_symm_apply, ← he, ← ha, DFunLike.coe_fn_eq]

include hN

/-- **Rationality of modular forms is read off from the `q`-expansion.** Let `N ≥ 4`, and let `K` be
a field with an embedding into `ℂ`. A modular form of weight `k` for `Γ₁(N)` is the avatar of an
arithmetic modular form over `K` if and only if the coefficients of its `q`-expansion at `i∞` lie in
`K`. -/
theorem exists_arithmeticForm_iff_qExpansion_coeff_mem (F : ModularForm (Gamma1 N) k) :
    (∃ f : arithmeticForms K N k, analyticAvatar k (extendScalarsRule ℂ f.val) = F) ↔
      ∀ n, (qExpansion 1 F).coeff n ∈ Set.range (algebraMap K ℂ) :=
  exists_analyticAvatar_iff_qExpansion_coeff_mem K arithmeticForms_le_weakArithmeticForms
    (arithmeticForms.coe_extendScalars ℂ) (arithmeticFormsEquivModularForm hN k).toEquiv
    (coe_arithmeticFormsEquivModularForm_apply hN)
    (arithmeticForms.mem_range_extendScalars_iff_coeff (canonicalTateExpansion_injective hN K)) F

/-- **Rationality of cusp forms is read off from the `q`-expansion.** Let `N ≥ 4`, and let `K` be a
field with an embedding into `ℂ`. A cusp form of weight `k` for `Γ₁(N)` is the avatar of an
arithmetic cusp form over `K` if and only if its `q`-expansion at `i∞` has coefficients in `K`. -/
theorem exists_arithmeticCuspForm_iff_qExpansion_coeff_mem (F : CuspForm (Gamma1 N) k) :
    (∃ f : arithmeticCuspForms K N k, analyticAvatar k (extendScalarsRule ℂ f.val) = F) ↔
      ∀ n, (qExpansion 1 F).coeff n ∈ Set.range (algebraMap K ℂ) :=
  exists_analyticAvatar_iff_qExpansion_coeff_mem K arithmeticCuspForms_le_weakArithmeticForms
    (arithmeticCuspForms.coe_extendScalars ℂ) (arithmeticCuspFormsEquivCuspForm hN k).toEquiv
    (coe_arithmeticCuspFormsEquivCuspForm_apply hN)
    (arithmeticCuspForms.mem_range_extendScalars_iff_coeff
      (canonicalTateExpansion_injective hN K)) F

end Rationality

end TauCeti
