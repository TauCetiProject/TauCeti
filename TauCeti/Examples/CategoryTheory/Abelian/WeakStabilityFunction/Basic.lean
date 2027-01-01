/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import TauCeti.Algebra.Category.FGModuleCat.Finrank
public import TauCeti.Algebra.Category.FGModuleCat.Quotient
public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.Torsion
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# Checks: weak stability functions

* The zero charge is a weak stability function on any essentially small abelian category. Its
  zero-charge subcategory is everything (`zeroCharge_zero`), and every nonzero object is semistable
  of slope `+∞` (`isSemistable_zero`).
* On finitely generated modules over a Noetherian ring `R`, in any universe in which `R` is small,
  in particular on finite-dimensional vector spaces, no weak stability function has the charge
  `Z([V]) = (Module.finrank R V : ℂ)` (`not_exists_centralCharge_eq_finrank`). This includes the
  zero ring, over which every module is zero but has `Module.finrank` equal to `1`.
* On finitely generated `k[x]`-modules, `Z = i·rank` is a weak stability function (`rank`) whose
  zero-charge subcategory is the torsion modules (`zeroCharge_rank_iff`), which are also the modules
  of slope `+∞` (`slope_rank_eq_top_iff`). A nonzero torsion-free module is semistable of slope `0`
  (`isSemistable_rank_of_isTorsionFree`, `slope_rank_of_isTorsionFree`).
* With `Z = i·rank`, the short exact sequence `0 → x·k[x] → k[x] → k → 0` (`quotientSequence` for
  the polynomial `x`) has slopes `0, 0, +∞` (`slope_quotientSequence_X`). So `μ(A) < μ(B)` holds
  while `μ(A) < μ(E)` fails (`slope_X₁_lt_slope_X₃_quotientSequence_X`): the strict see-saw holds
  only in the form of `CategoryTheory.WeakStabilityFunction.slope_X₁_lt_slope_X₃_iff`.
* `k[x]` is stable (`isStable_polynomial`), but its subobject `x·k[x]` has the slope of `k[x]`
  (`slope_X₁_quotientSequence_X_eq`): stability does not make proper subobjects have smaller slope.
* `k[x] ⊕ k` is not semistable (`not_isSemistable_sumModule`): the subobject `k` has slope `+∞`,
  above the slope `0` of the quotient (`slope_inr_sumModule`). Yet every quotient of `k[x] ⊕ k` has
  slope at least `0 = μ(k[x] ⊕ k)` (`slope_sumModule_le_slope_cokernel`), so semistability cannot be
  tested on quotients alone.
* For a nonnegative cut, the slope classes are the torsion and torsion-free modules. For a
  negative cut they are all modules and the zero modules, respectively.
-/

public section

noncomputable section

open CategoryTheory Limits Polynomial

namespace TauCeti.Examples.WeakStabilityFunction

universe w v u

/-! ### The zero charge -/

section Zero

variable (C : Type u) [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

/-- The zero central charge, a weak stability function on any essentially small abelian category:
the condition on nonzero charges is vacuous. -/
def zero : WeakStabilityFunction.{w} C where
  centralCharge := 0
  arg_pos _ h := absurd (zero_apply _) h

/-- **`Z = 0`: the zero-charge subcategory is everything.** -/
theorem zeroCharge_zero : (zero C).zeroCharge = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ (zero C).zeroCharge_def.2 (zero_apply _)

/-- **`Z = 0`: every nonzero object is semistable, of slope `+∞`.** -/
theorem isSemistable_zero {X : C} (hX : ¬ IsZero X) :
    (zero C).IsSemistable X ∧ (zero C).slope X = ⊤ := by
  have h : (zero C).zeroCharge X := by rw [zeroCharge_zero]; trivial
  exact ⟨WeakStabilityFunction.isSemistable_of_zeroCharge hX h,
    (zero C).slope_eq_top_of_zeroCharge h⟩

end Zero

/-! ### `Z = Module.finrank R` on finitely generated modules -/

section Ring

variable (R : Type u) [Ring R] [IsNoetherianRing R] [Small.{v} R]

/-- **The charge `Z([V]) = (Module.finrank R V : ℂ)` is not a weak stability function** on finitely
generated modules `V` over a Noetherian ring `R`, in any universe `v` in which `R` is small, in
particular on finite-dimensional vector spaces. This includes the zero ring, over which every module
is zero but has `Module.finrank` equal to `1` (`Module.finrank_subsingleton`). -/
theorem not_exists_centralCharge_eq_finrank :
    ¬ ∃ W : WeakStabilityFunction.{u} (FGModuleCat.{v} R),
      ∀ V : FGModuleCat.{v} R, W.centralCharge (AbelianK0.of V) = Module.finrank R V := by
  rintro ⟨W, hW⟩
  cases subsingleton_or_nontrivial R
  · -- over the zero ring, `Shrink R` is a zero object: its class in `K₀` is `0`, its finrank `1`
    have h := hW (FGModuleCat.of R (Shrink.{v} R))
    rw [AbelianK0.of_eq_zero_of_isZero (FGModuleCat.isZero_iff_subsingleton.2
      (Shrink.linearEquiv R R).toEquiv.subsingleton), map_zero, Module.finrank_subsingleton,
      Nat.cast_one] at h
    exact zero_ne_one h
  · -- the charge of `R`, as the module `Shrink R` in universe `v`, would be `1`, of argument `0`
    have h := W.arg_pos (FGModuleCat.of R (Shrink.{v} R))
    rw [hW, (Shrink.linearEquiv R R).finrank_eq, Module.finrank_self, Nat.cast_one,
      Complex.arg_one] at h
    exact lt_irrefl 0 (h one_ne_zero)

end Ring

/-! ### `Z = i·rank` on finitely generated `k[x]`-modules -/

section Rank

variable (k : Type u) [Field k]

/-- **`Z = i·rank` is a weak stability function** on finitely generated `k[x]`-modules, the lift of
finrank (`TauCeti.AbelianK0.AdditiveInvariant.finrank`) followed by `n ↦ n·i`: the charge of a
module of positive rank lies on the positive imaginary axis. -/
def rank : WeakStabilityFunction.{u} (FGModuleCat.{u} k[X]) where
  centralCharge :=
    (zmultiplesHom ℂ Complex.I).comp (AbelianK0.lift (AbelianK0.AdditiveInvariant.finrank k[X]))
  arg_pos M h := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AbelianK0.lift_of,
      AbelianK0.AdditiveInvariant.finrank_obj, zmultiplesHom_apply, natCast_zsmul,
      nsmul_eq_mul] at h ⊢
    have hr : (0 : ℝ) < Module.finrank k[X] M :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h' ↦ h (by rw [h', Nat.cast_zero, zero_mul]))
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_mul hr, Complex.arg_I]
    exact Real.pi_div_two_pos

/-- The charge of `M` is `i` times the rank of `M`. -/
theorem rank_centralCharge_of (M : FGModuleCat.{u} k[X]) :
    (rank k).centralCharge (AbelianK0.of M) = Module.finrank k[X] M * Complex.I := by
  simp [rank]

/-- A module of positive rank has slope `0`. -/
theorem slope_rank_of_finrank_ne_zero {M : FGModuleCat.{u} k[X]}
    (h : Module.finrank k[X] M ≠ 0) : (rank k).slope M = 0 := by
  rw [WeakStabilityFunction.slope_def, rank_centralCharge_of,
    Complex.chargeSlope_of_im_pos (by simpa using Nat.pos_of_ne_zero h)]
  simp

/-- A nonzero torsion-free module has slope `0`. -/
theorem slope_rank_of_isTorsionFree {N : FGModuleCat.{u} k[X]} [Module.IsTorsionFree k[X] N]
    (hN : ¬ IsZero N) : (rank k).slope N = 0 := by
  have : Nontrivial N :=
    not_subsingleton_iff_nontrivial.1 (mt FGModuleCat.isZero_iff_subsingleton.2 hN)
  exact slope_rank_of_finrank_ne_zero k Module.finrank_pos.ne'

/-- A module of rank zero has slope `+∞`. -/
theorem slope_rank_of_finrank_eq_zero {M : FGModuleCat.{u} k[X]}
    (h : Module.finrank k[X] M = 0) : (rank k).slope M = ⊤ :=
  (rank k).slope_eq_top_iff.2 (by simp [rank_centralCharge_of, h])

/-- Every slope is `0` or `+∞`. -/
theorem slope_rank_mem (M : FGModuleCat.{u} k[X]) :
    (rank k).slope M ∈ ({0, ⊤} : Set (WithTop ℝ)) := by
  by_cases h : Module.finrank k[X] M = 0
  · simp [slope_rank_of_finrank_eq_zero k h]
  · simp [slope_rank_of_finrank_ne_zero k h]

/-- Every slope is at least `0`. -/
theorem zero_le_slope_rank (M : FGModuleCat.{u} k[X]) : 0 ≤ (rank k).slope M :=
  (slope_rank_mem k M).elim Eq.ge fun h ↦ le_top.trans_eq h.symm

/-- A module of positive rank is nonzero. -/
theorem not_isZero_of_finrank_ne_zero {M : FGModuleCat.{u} k[X]}
    (h : Module.finrank k[X] M ≠ 0) : ¬ IsZero M := fun hM ↦
  have := FGModuleCat.isZero_iff_subsingleton.1 hM
  h Module.finrank_zero_of_subsingleton

/-- Rank factors through `K₀`: a relation `[M] = [N] + [P]` gives `rank M = rank N + rank P`. -/
theorem finrank_eq_add_of_eq {M N P : FGModuleCat.{u} k[X]}
    (h : AbelianK0.of M = AbelianK0.of N + AbelianK0.of P) :
    Module.finrank k[X] M = Module.finrank k[X] N + Module.finrank k[X] P := by
  have := congrArg (AbelianK0.lift (AbelianK0.AdditiveInvariant.finrank k[X])) h
  simp only [map_add, AbelianK0.lift_of, AbelianK0.AdditiveInvariant.finrank_obj] at this
  exact_mod_cast this

/-- **`A⁰` is the torsion modules** for `Z = i·rank`. -/
theorem zeroCharge_rank_iff {M : FGModuleCat.{u} k[X]} :
    (rank k).zeroCharge M ↔ Module.IsTorsion k[X] M := by
  simp [rank_centralCharge_of, Complex.I_ne_zero, ← Module.finrank_eq_zero_iff_isTorsion]

/-- The modules of slope `+∞` are the torsion modules. -/
theorem slope_rank_eq_top_iff {M : FGModuleCat.{u} k[X]} :
    (rank k).slope M = ⊤ ↔ Module.IsTorsion k[X] M := by
  rw [(rank k).slope_eq_top_iff, ← Module.finrank_eq_zero_iff_isTorsion]
  simp [rank_centralCharge_of]

/-! ### The sequence `0 → x·k[x] → k[x] → k → 0` -/

/-- The finitely generated `k[x]`-module `k[x]`. -/
abbrev polynomialModule : FGModuleCat.{u} k[X] :=
  FGModuleCat.of k[X] k[X]

/-- The module `k[x]` has rank `1`. -/
theorem finrank_polynomialModule : Module.finrank k[X] (polynomialModule k) = 1 :=
  Module.finrank_self k[X]

/-- The finitely generated `k[x]`-module `k = k[x]/(x)`. -/
abbrev residueModule : FGModuleCat.{u} k[X] :=
  FGModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})

/-- The short complex `0 → (p) → k[x] → k[x]/(p) → 0` of finitely generated `k[x]`-modules. -/
abbrev quotientSequence (p : k[X]) : ShortComplex (FGModuleCat.{u} k[X]) :=
  FGModuleCat.quotientShortComplex (polynomialModule k) (Ideal.span {p})

/-- The module `k[x]/(p)` is torsion, of rank zero, for `p ≠ 0`: `p` kills it. -/
theorem finrank_quotientSequence_X₃ {p : k[X]} (hp : p ≠ 0) :
    Module.finrank k[X] (quotientSequence k p).X₃ = 0 :=
  Module.finrank_eq_zero_iff_isTorsion.2
    (Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self p)
      (mem_nonZeroDivisors_of_ne_zero hp))

/-- The module `k = k[x]/(x)` is torsion, of rank zero. -/
theorem finrank_residueModule : Module.finrank k[X] (residueModule k) = 0 :=
  finrank_quotientSequence_X₃ k X_ne_zero

/-- The module `k = k[x]/(x)` is nonzero. -/
theorem not_isZero_residueModule : ¬ IsZero (residueModule k) := by
  rw [FGModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
  exact Ideal.Quotient.nontrivial_iff.2 (mt Ideal.span_singleton_eq_top.1 not_isUnit_X)

/-- **Slopes `0, 0, +∞`** along `0 → x·k[x] → k[x] → k → 0`, for `Z = i·rank`. -/
theorem slope_quotientSequence_X :
    (rank k).slope (quotientSequence k X).X₁ = 0 ∧ (rank k).slope (quotientSequence k X).X₂ = 0 ∧
      (rank k).slope (quotientSequence k X).X₃ = ⊤ := by
  have hS : (quotientSequence k X).ShortExact := FGModuleCat.shortExact_quotientShortComplex _ _
  have h := finrank_eq_add_of_eq k (AbelianK0.of_shortExact hS)
  have h₂ : Module.finrank k[X] (quotientSequence k X).X₂ = 1 := finrank_polynomialModule k
  have h₃ := finrank_quotientSequence_X₃ k X_ne_zero
  refine ⟨slope_rank_of_finrank_ne_zero k ?_, slope_rank_of_finrank_ne_zero k (by omega),
    slope_rank_of_finrank_eq_zero k h₃⟩
  omega

/-- **The strict see-saw holds only in its stated form**: along `0 → x·k[x] → k[x] → k → 0`,
`μ(A) < μ(B)` while `μ(A) < μ(E)` fails. -/
theorem slope_X₁_lt_slope_X₃_quotientSequence_X :
    (rank k).slope (quotientSequence k X).X₁ < (rank k).slope (quotientSequence k X).X₃ ∧
      ¬ (rank k).slope (quotientSequence k X).X₁ < (rank k).slope (quotientSequence k X).X₂ := by
  obtain ⟨h₁, h₂, h₃⟩ := slope_quotientSequence_X k
  rw [h₁, h₂, h₃]
  exact ⟨WithTop.coe_lt_top 0, lt_irrefl 0⟩

/-! ### Torsion-free modules are semistable, and `k[x]` is stable -/

/-- A nonzero torsion-free module is semistable. -/
theorem isSemistable_rank_of_isTorsionFree {N : FGModuleCat.{u} k[X]} [Module.IsTorsionFree k[X] N]
    (hN : ¬ IsZero N) : (rank k).IsSemistable N :=
  WeakStabilityFunction.isSemistable_iff.2 ⟨hN, fun Y i _ hY ↦ by
    have hi := (FGModuleCat.mono_iff_injective i).1 inferInstance
    have : Module.IsTorsionFree k[X] Y := hi.moduleIsTorsionFree _ (map_smul i.hom.hom)
    rw [slope_rank_of_isTorsionFree k hY, slope_rank_of_isTorsionFree k hN]⟩

/-- **`k[x]` is stable** for `Z = i·rank`: `k[x]` is torsion-free, so semistable of slope `0`. So a
nonzero submodule has rank `1` and slope `0`, and its quotient has rank `0` and slope `+∞`. -/
theorem isStable_polynomial : (rank k).IsStable (polynomialModule k) where
  not_isZero := not_isZero_of_finrank_ne_zero k (by simp)
  slope_lt_slope_cokernel Y i _ hY _ := by
    have h₀ : ¬ IsZero (polynomialModule k) := not_isZero_of_finrank_ne_zero k (by simp)
    have hle := (isSemistable_rank_of_isTorsionFree k h₀).slope_le_of_mono i hY
    rw [slope_rank_of_isTorsionFree k h₀] at hle
    have hY' : Module.finrank k[X] Y ≠ 0 := fun h ↦
      absurd (slope_rank_of_finrank_eq_zero k h ▸ hle) (by simp)
    have h := finrank_eq_add_of_eq k (AbelianK0.of_eq_add_of_cokernel i)
    rw [finrank_polynomialModule] at h
    rw [slope_rank_of_finrank_ne_zero k hY', slope_rank_of_finrank_eq_zero k (by omega)]
    exact WithTop.top_pos

/-- **…but a proper subobject of a stable object may have the same slope**: the subobject
`x·k[x]` of `k[x]` is proper and has the slope `0` of `k[x]`. -/
theorem slope_X₁_quotientSequence_X_eq :
    Mono (quotientSequence k X).f ∧ ¬ IsIso (quotientSequence k X).f ∧
      (rank k).slope (quotientSequence k X).X₁ = (rank k).slope (quotientSequence k X).X₂ :=
  have hS : (quotientSequence k X).ShortExact := FGModuleCat.shortExact_quotientShortComplex _ _
  ⟨hS.mono_f, fun h ↦ not_isZero_residueModule k (hS.isIso_f_iff.1 h),
    (slope_quotientSequence_X k).1.trans (slope_quotientSequence_X k).2.1.symm⟩

/-! ### `k[x] ⊕ k` -/

/-- The finitely generated `k[x]`-module `k[x] ⊕ k`. -/
abbrev sumModule : FGModuleCat.{u} k[X] :=
  polynomialModule k ⊞ residueModule k

/-- `k[x] ⊕ k` has rank `1`, so slope `0`. -/
theorem slope_sumModule : (rank k).slope (sumModule k) = 0 := by
  have h : Module.finrank k[X] (sumModule k) = _ :=
    finrank_eq_add_of_eq k (AbelianK0.of_biprod (polynomialModule k) (residueModule k))
  rw [finrank_polynomialModule, finrank_residueModule] at h
  exact slope_rank_of_finrank_ne_zero k (by omega)

/-- **The subobject `k` of `k[x] ⊕ k` has slope `+∞`, the quotient by it slope `0`.** -/
theorem slope_inr_sumModule :
    (rank k).slope (residueModule k) = ⊤ ∧
      (rank k).slope (cokernel (biprod.inr : residueModule k ⟶ sumModule k)) = 0 := by
  refine ⟨slope_rank_of_finrank_eq_zero k (finrank_residueModule k),
    slope_rank_of_finrank_ne_zero k fun h0 ↦ ?_⟩
  have h := finrank_eq_add_of_eq k
    (AbelianK0.of_eq_add_of_cokernel (biprod.inr : residueModule k ⟶ sumModule k))
  rw [finrank_residueModule, h0] at h
  have hE := slope_sumModule k
  rw [slope_rank_of_finrank_eq_zero k h] at hE
  simp at hE

/-- **`k[x] ⊕ k` is not semistable**: its subobject `k` has slope `+∞`, above the slope `0` of
`(k[x] ⊕ k)/k`. -/
theorem not_isSemistable_sumModule : ¬ (rank k).IsSemistable (sumModule k) := fun h ↦ by
  have hQ : ¬ IsZero (cokernel (biprod.inr : residueModule k ⟶ sumModule k)) := fun hQ ↦ by
    have := (slope_inr_sumModule k).2
    rw [(rank k).slope_eq_top_of_isZero hQ] at this
    simp at this
  have := h.slope_le_slope_cokernel biprod.inr (not_isZero_residueModule k) hQ
  rw [(slope_inr_sumModule k).1, (slope_inr_sumModule k).2] at this
  simp at this

/-- **…yet every quotient `(k[x] ⊕ k)/Y` has slope at least `μ(k[x] ⊕ k) = 0`**: for `Z = i·rank`,
every slope is `0` or `+∞`. So semistability cannot be tested on quotients alone. -/
theorem slope_sumModule_le_slope_cokernel {Y : FGModuleCat.{u} k[X]} (i : Y ⟶ sumModule k) :
    (rank k).slope (sumModule k) ≤ (rank k).slope (cokernel i) := by
  rw [slope_sumModule]
  exact zero_le_slope_rank k (cokernel i)

/-! ### The torsion pair at a slope for `Z = i·rank` -/

variable {b : ℝ} {M : FGModuleCat.{u} k[X]}

/-- At a nonnegative cut, the torsion class consists of the torsion modules. -/
theorem torsion_rank_iff_of_nonneg (hb : 0 ≤ b) :
    (rank k).torsion b M ↔ Module.IsTorsion k[X] M := by
  refine ⟨fun h ↦ ?_, fun h ↦ (rank k).zeroCharge_le_torsion b M ((zeroCharge_rank_iff k).2 h)⟩
  -- Apply the dual criterion for torsion quotients to M / 0.
  let e := (⊥ : Submodule k[X] M).quotEquivOfEqBot rfl
  refine Module.IsTorsion.of_surjective (f := e.toLinearMap) ?_ e.surjective
  refine Submodule.isTorsion_quotient_of_forall_dual_eq_zero fun φ _ ↦ ?_
  have hs : (rank k).slope (polynomialModule k) ≤ b := by
    rw [slope_rank_of_finrank_ne_zero k (by simp)]
    exact WithTop.coe_nonneg.mpr hb
  have hz := h (FGModuleCat.ofHom φ : M ⟶ polynomialModule k)
    ⟨(isStable_polynomial k).isSemistable, hs⟩
  rw [FGModuleCat.hom_ext_iff, ObjectProperty.zero_hom, ModuleCat.hom_zero] at hz
  exact (FGModuleCat.hom_hom_ofHom φ).symm.trans hz

/-- At a nonnegative cut, the torsion-free class consists of the torsion-free modules. -/
theorem torsionFree_rank_iff_of_nonneg (hb : 0 ≤ b) :
    (rank k).torsionFree b M ↔ Module.IsTorsionFree k[X] M := by
  constructor
  · intro h
    let T := Submodule.torsion k[X] M
    let A := FGModuleCat.of k[X] T
    have hA : (rank k).zeroCharge A := (zeroCharge_rank_iff k).2 Submodule.torsion_isTorsion
    let f : A ⟶ M := FGModuleCat.ofHom T.subtype
    have : Mono f := (FGModuleCat.mono_iff_injective f).2 T.subtype_injective
    have hz := (rank k).isZero_of_zeroCharge_of_torsionFree b hA
      (((rank k).torsionFree b).prop_of_mono f h)
    exact Submodule.isTorsionFree_iff_torsion_eq_bot.mpr
      (Submodule.subsingleton_iff_eq_bot.mp (FGModuleCat.isZero_iff_subsingleton.mp hz))
  · intro h
    rintro N f ⟨hs, hN⟩
    have ht : Module.IsTorsion k[X] N := (torsion_rank_iff_of_nonneg k hb).mp
      (ObjectProperty.torsion_of_prop_of_lt (rank k).IsSemistable (rank k).slope
        (b : WithTop ℝ) hs hN)
    refine FGModuleCat.hom_ext ?_
    rw [ObjectProperty.zero_hom, ModuleCat.hom_zero]
    exact LinearMap.ext fun x ↦ f.hom.hom.torsion_le_ker (@ht x)

/-- At a negative cut, every module lies in the torsion class. -/
theorem torsion_rank_eq_top_of_neg (hb : b < 0) : (rank k).torsion b = ⊤ := by
  refine top_unique ?_
  rintro M _ N _ ⟨_, hN⟩
  exact (hb.not_ge (WithTop.coe_nonneg.mp ((zero_le_slope_rank k N).trans hN))).elim

/-- At a negative cut, only zero modules are torsion-free. -/
theorem torsionFree_rank_iff_of_neg (hb : b < 0) :
    (rank k).torsionFree b M ↔ IsZero M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((rank k).torsionFree b).prop_of_isZero h⟩
  apply (IsZero.iff_id_eq_zero M).2
  apply (Preadditive.isSeparator_iff _).1 (FGModuleCat.isSeparator k[X])
  intro f
  rw [Category.comp_id]
  have hb' : (b : WithTop ℝ) < 0 := by exact_mod_cast hb
  exact h f ⟨(isStable_polynomial k).isSemistable, hb'.trans_le (zero_le_slope_rank k _)⟩

end Rank

end TauCeti.Examples.WeakStabilityFunction
