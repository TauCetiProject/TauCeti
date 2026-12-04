/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.LinearAlgebra.SymmetricAlgebra.HomogeneousLocalization
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Localization
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Picard
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Alternating.RowOperation
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The canonical sheaf of projective space

Let `M` be a module over a commutative ring `R` with a basis `b` indexed by `Fin (n + 1)`, and let
`ℙ = Proj (Sym M)` be the corresponding projective space of relative dimension `n` over `R`. The
sheaf `Ωⁿ_{ℙ/R}` of top-degree relative differential forms is the twisting sheaf `𝒪(-n-1)`
(`Module.Basis.differentialFormsIsoTwistingSheaf`); in particular the canonical class of `ℙ` is
the class of `𝒪(-n-1)` in its Picard group (`Module.Basis.mk_differentialForms`), and over a field
it has degree `-(n + 1)` (`Module.Basis.picardTwistEquiv_mk_differentialForms`). For instance the
canonical bundle of the projective plane is `𝒪(-3)`, and that of the projective line is `𝒪(-2)`,
in agreement with `TauCeti.AlgebraicGeometry.projectiveLine.relativeDifferentialsIsoTwistingSheaf`
and with the same normalization of signs.

On the standard chart `D₊(b a)`, the differentials of the affine coordinates `b j / b a`, `j ≠ a`,
form a basis of `Ω_{ℙ/R}`, so their wedge, taken in the order `j = swap 0 a (m + 1)`, generates
`Ωⁿ_{ℙ/R}`. On an overlap `D₊(b a) ∩ D₊(b c)` the coordinate differentials of the two charts are
related by `d(b k / b a) = (b c / b a) • d(b k / b c) + (b k / b c) • d(b c / b a)` and
`d(b c / b a) = -(b c / b a)^2 • d(b a / b c)`; expanding the wedge, the second terms cancel
(`AlternatingMap.map_eq_of_forall_eq_add_smul`) and the wedge of the chart `a` is
`±(b c / b a)^(n + 1)` times that of the chart `c`. With the sign `+` on `D₊(b 0)` and `-` on the
other charts, these local generators change exactly as the standard generators `(b a)^(-n-1)` of
`𝒪(-n-1)`, and the chart isomorphisms glue.

## Main declarations

* `Module.Basis.exteriorPowerRelativeDifferentialsIso`: `⋀ⁿ Ω_{ℙ/R} ≅ 𝒪(-n-1)`, with its value
  on the standard generators `exteriorPowerRelativeDifferentialsIso_inv_app_chartGenerator`;
* `Module.Basis.differentialFormsIsoTwistingSheaf`: `Ωⁿ_{ℙ/R} ≅ 𝒪(-n-1)`;
* `Module.Basis.mk_differentialForms`: the canonical class is `[𝒪(-n-1)]`;
* `Module.Basis.picardTwistEquiv_mk_differentialForms`: over a field, under `Pic ℙ ≃ ℤ` the
  canonical class is `-(n + 1)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Example II.8.20.1 (the canonical sheaf of `ℙⁿ` is
  `𝒪(-n-1)`).
* The case of the projective plane is adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Polynomial/Canonical.lean`
  (`AlgebraicGeometry.Proj.differentialFormsTwoIsoTwistingSheaf`), which glues the same chart
  isomorphisms on the polynomial projective plane. The chart-by-chart construction follows
  `TauCeti.AlgebraicGeometry.projectiveLine.relativeDifferentialsIsoTwistingSheaf`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite HomogeneousLocalization TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveSpace

/-- The `m`-th affine coordinate index of the chart `D₊(b a)`: the image of `m + 1` under the
transposition of `0` and `a`. -/
private abbrev chartCoord {n : ℕ} (a : Fin (n + 1)) (m : Fin n) : Fin (n + 1) :=
  Equiv.swap 0 a m.succ

/-- The sign of the standard generator of top forms on the chart `D₊(b a)`. -/
private abbrev chartSign {n : ℕ} (a : Fin (n + 1)) : ℤ :=
  if a = 0 then 1 else -1

private theorem chartCoord_ne {n : ℕ} (a : Fin (n + 1)) (m : Fin n) : chartCoord a m ≠ a := by
  simp [chartCoord, Equiv.swap_apply_eq_iff, Fin.succ_ne_zero]

private theorem chartCoord_injective {n : ℕ} (a : Fin (n + 1)) :
    Function.Injective (chartCoord (n := n) a) :=
  (Equiv.swap 0 a).injective.comp (Fin.succ_injective n)

/-- For two nonzero charts `a' + 1 ≠ c' + 1`, exchanging `a' + 1` and `c' + 1` in the coordinates of
the first chart gives the coordinates of the second, after exchanging the positions `a'`
and `c'`. -/
private theorem swap_chartCoord_succ {n : ℕ} {a' c' : Fin n} (hac' : a' ≠ c') (m : Fin n) :
    Equiv.swap a'.succ c'.succ (chartCoord a'.succ m) =
      chartCoord c'.succ (Equiv.swap a' c' m) := by
  unfold chartCoord
  have h0a : (0 : Fin (n + 1)) ≠ a'.succ := (Fin.succ_ne_zero _).symm
  have h0c : (0 : Fin (n + 1)) ≠ c'.succ := (Fin.succ_ne_zero _).symm
  have hsucc : a'.succ ≠ c'.succ := fun h ↦ hac' (Fin.succ_injective _ h)
  rcases eq_or_ne m a' with rfl | h1
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h0a h0c,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  rcases eq_or_ne m c' with rfl | h2
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hsucc.symm,
      Equiv.swap_apply_right, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hsucc]
  · have h1' : m.succ ≠ a'.succ := fun h ↦ h1 (Fin.succ_injective _ h)
    have h2' : m.succ ≠ c'.succ := fun h ↦ h2 (Fin.succ_injective _ h)
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1',
      Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h2']

variable {S N P : Type*} [CommRing S] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]

/-- Exchanging `a` and `c` in the coordinates of the chart `a` gives the coordinates of the
chart `c`, up to the sign `-(chartSign a * chartSign c)`. -/
private theorem map_swap_chartCoord {n : ℕ} (w : N [⋀^Fin n]→ₗ[S] P) {a c : Fin (n + 1)}
    (hac : a ≠ c) (du : Fin (n + 1) → N) :
    w (fun m ↦ du (Equiv.swap a c (chartCoord a m))) =
      (-(chartSign a * chartSign c)) • w (fun m ↦ du (chartCoord c m)) := by
  by_cases ha : a = 0
  · subst ha
    have hc : c ≠ 0 := fun h ↦ hac h.symm
    simp [chartSign, hc, chartCoord]
  by_cases hc : c = 0
  · subst hc
    simp [chartSign, ha, chartCoord, Equiv.swap_comm a 0]
  obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha
  obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.mpr hc
  have hac' : a' ≠ c' := fun h ↦ hac (h ▸ rfl)
  have hperm : (fun m ↦ du (Equiv.swap a'.succ c'.succ (chartCoord a'.succ m))) =
      (fun m ↦ du (chartCoord c'.succ m)) ∘ Equiv.swap a' c' :=
    funext fun m ↦ congrArg du (swap_chartCoord_succ hac' m)
  rw [hperm, w.map_swap _ hac']
  simp [chartSign, ha, hc]

/-- The coordinate differentials of the chart `a`, expanded in those of a chart `c ≠ a`: their
wedge is `-(t c)^(n + 1)` times the wedge of the coordinate differentials of `c` with `c` and `a`
exchanged. Here `t` and `u` are the coordinates of the two charts, with `t k = t c * u k` and
`t c * u a = 1`, so that `dt c = -(t c)^2 du a`. -/
private theorem map_chartCoord_eq_smul {n : ℕ} (w : N [⋀^Fin n]→ₗ[S] P) {a c : Fin (n + 1)}
    (hac : a ≠ c) (t u : Fin (n + 1) → S) (dt du : Fin (n + 1) → N)
    (hdt : ∀ k, dt k = t c • du k + u k • dt c) (hdc : t c • du a + u a • dt c = 0)
    (hu : t c * u a = 1) (huc : u c = 1) (hduc : du c = 0) :
    w (fun m ↦ dt (chartCoord a m)) =
      (t c ^ n * -t c) • w (fun m ↦ du (Equiv.swap a c (chartCoord a m))) := by
  classical
  set τ := t c
  -- The differential of the ratio between the two charts.
  have hdtc : dt c = -(τ ^ 2) • du a := by
    calc dt c = (τ * u a) • dt c := by rw [hu, one_smul]
      _ = τ • (u a • dt c) := mul_smul _ _ _
      _ = -(τ ^ 2) • du a := by
        rw [eq_neg_of_add_eq_zero_right hdc, smul_neg, smul_smul, pow_two, neg_smul]
  -- The position `p` of the coordinate `c` in the chart `a`.
  have hne : Equiv.swap 0 a c ≠ 0 := by
    simpa [Equiv.swap_apply_eq_iff] using hac.symm
  set p : Fin n := (Equiv.swap 0 a c).pred hne with hp
  have hcp : chartCoord a p = c := by simp [chartCoord, hp]
  -- Each coordinate differential of the chart `a` is `τ (du k - τ u k du a)`.
  let v : Fin n → N := fun m ↦ du (chartCoord a m) - (τ * u (chartCoord a m)) • du a
  have hv : (fun m ↦ dt (chartCoord a m)) = fun m ↦ τ • v m := by
    funext m
    simp only [v]
    rw [hdt, hdtc, smul_smul, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  -- Removing the multiples of the entry at `p`, which is `-τ du a`, leaves the value unchanged.
  let W : Fin n → N := Function.update (fun m ↦ du (chartCoord a m)) p (-τ • du a)
  have hvW : w v = w W := by
    refine w.map_eq_of_forall_eq_add_smul (fun m ↦ if m = p then 0 else u (chartCoord a m)) p
      (by simp) fun m ↦ ?_
    by_cases hm : m = p
    · subst hm
      simp [v, W, hcp, huc, hduc, sub_eq_add_neg, neg_smul]
    · simp [v, W, hm, sub_eq_add_neg, smul_smul, neg_smul, mul_comm]
  have hW : w W = -τ • w (fun m ↦ du (Equiv.swap a c (chartCoord a m))) := by
    rw [w.map_update_smul]
    congr 2
    funext m
    by_cases hm : m = p
    · subst hm
      simp [hcp]
    · have h₁ : chartCoord a m ≠ c := fun h ↦ hm (chartCoord_injective a (h.trans hcp.symm))
      rw [Function.update_of_ne hm, Equiv.swap_apply_of_ne_of_ne (chartCoord_ne a m) h₁]
  rw [hv, w.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hvW, hW,
    smul_smul]

/-- **Change of chart for top forms.** Let `t` and `u` be the affine coordinates of two charts
`a ≠ c` of projective space, with differentials `dt` and `du`, so that `t k = t c * u k` and
`t c * u a = 1`. Then the signed wedge of the coordinate differentials of the chart `a` is
`(t c)^(n + 1)` times that of the chart `c`. -/
private theorem wedge_transition {n : ℕ} (w : N [⋀^Fin n]→ₗ[S] P) {a c : Fin (n + 1)}
    (hac : a ≠ c) (t u : Fin (n + 1) → S) (dt du : Fin (n + 1) → N)
    (hdt : ∀ k, dt k = t c • du k + u k • dt c) (hdc : t c • du a + u a • dt c = 0)
    (hu : t c * u a = 1) (huc : u c = 1) (hduc : du c = 0) :
    chartSign a • w (fun m ↦ dt (chartCoord a m)) =
      t c ^ (n + 1) • chartSign c • w (fun m ↦ du (chartCoord c m)) := by
  have hsq : (chartSign a : S) * chartSign a = 1 := by
    unfold chartSign
    split_ifs <;> simp
  rw [map_chartCoord_eq_smul w hac t u dt du hdt hdc hu huc hduc, map_swap_chartCoord w hac,
    ← Int.cast_smul_eq_zsmul S, ← Int.cast_smul_eq_zsmul S, ← Int.cast_smul_eq_zsmul S,
    smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [Int.cast_neg, Int.cast_mul]
  linear_combination (t c ^ (n + 1) * (chartSign c : S)) * hsq

end TauCeti.AlgebraicGeometry.ProjectiveSpace

namespace Module.Basis

open TauCeti.AlgebraicGeometry.ProjectiveSpace

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}
  (b : Module.Basis (Fin (n + 1)) R M)

local notation "𝒮" => homogeneousSubmodule R M
local notation "ℙ" => Proj (homogeneousSubmodule R M)
local notation "ιₛ" => _root_.SymmetricAlgebra.ι R M

/-- The coordinate `b a` is a linear form. -/
private theorem ι_mem (a : Fin (n + 1)) : ιₛ (b a) ∈ 𝒮 1 :=
  ι_mem_homogeneousSubmodule R M (b a)

/-- The standard chart `D₊(b a)`. -/
private abbrev chart (a : Fin (n + 1)) : (ℙ).Opens :=
  Proj.basicOpen 𝒮 (ιₛ (b a))

private theorem isAffineOpen_chart (a : Fin (n + 1)) : IsAffineOpen (chart b a) :=
  Proj.isAffineOpen_basicOpen 𝒮 _ (ι_mem b a) one_pos

private theorem iSup_chart : ⨆ a, chart b a = ⊤ :=
  iSup_basicOpen_ι_eq_top R M b b.span_eq

/-- The coordinate ratio `b j / b a`, restricted to an open contained in the chart `D₊(b a)`. -/
private def ratio (a j : Fin (n + 1)) {V : (ℙ).Opens} (h : V ≤ chart b a) : Γ(ℙ, V) :=
  (ℙ).presheaf.map (homOfLE h).op
    (Proj.awayToSection 𝒮 (ιₛ (b a)) (awayLinearMap R (b a) (b j)))

private theorem val_ratio (a j : Fin (n + 1)) {V : (ℙ).Opens} (h : V ≤ chart b a) (x : V) :
    ((ratio b a j h).val x).val = Localization.mk (ιₛ (b j)) ⟨ιₛ (b a), h x.property⟩ := by
  rw [ratio, awayLinearMap_apply]
  -- `erw`: the restricted section is evaluated at `x` through the inclusion `V ≤ D₊(b a)`, which
  -- is visible only after unfolding the restriction map of the structure sheaf of `Proj`.
  erw [Proj.val_awayToSection_mk_apply]
  simp only [pow_one]

private theorem ratio_self (a : Fin (n + 1)) {V : (ℙ).Opens} (h : V ≤ chart b a) :
    ratio b a a h = 1 := by
  rw [ratio, awayLinearMap_self, map_one, map_one]

private theorem ratio_mul (a c j : Fin (n + 1)) {V : (ℙ).Opens} (ha : V ≤ chart b a)
    (hc : V ≤ chart b c) : ratio b a c ha * ratio b c j hc = ratio b a j ha := by
  refine Subtype.ext <| funext fun (x : V) ↦ ?_
  have hmul : (ratio b a c ha * ratio b c j hc).val x =
      (ratio b a c ha).val x * (ratio b c j hc).val x := rfl
  rw [hmul]
  apply HomogeneousLocalization.val_injective
  let := x.val.isPrime
  rw [HomogeneousLocalization.val_mul, val_ratio, val_ratio, val_ratio, Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by
    -- Cross multiplication compares products of the same homogeneous coordinates.
    change ιₛ (b a) * (ιₛ (b c) * ιₛ (b j)) = (ιₛ (b a) * ιₛ (b c)) * ιₛ (b j)
    ring))

private theorem res_ratio (a j : Fin (n + 1)) {V W : (ℙ).Opens} (f : W ⟶ V) (h : V ≤ chart b a) :
    (ℙ).presheaf.map f.op (ratio b a j h) = ratio b a j (f.le.trans h) := by
  rw [ratio, ratio, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- On the chart `D₊(b a)`, the functions pulled back from `Spec R` are the constant fractions. -/
private theorem awayToSection_algebraMap (a : Fin (n + 1)) (r : R) :
    Proj.awayToSection 𝒮 (ιₛ (b a)) (algebraMap R (Away 𝒮 (ιₛ (b a))) r) =
      ((ℙ).baseRingToStructurePresheaf R).app (op (chart b a)) r := by
  let g := Proj.awayι 𝒮 (ιₛ (b a)) (ι_mem b a) one_pos
  have hpre := Proj.top_le_awayι_preimage_basicOpen (ι_mem b a) one_pos
  have hsec := Proj.awayToSection_comp_awayι_appLE (ι_mem b a) one_pos
  -- Pulling back to the affine chart is injective: it inverts `awayToSection`.
  have : IsIso (Proj.awayToSection 𝒮 (ιₛ (b a))) :=
    (Proj.basicOpenIsoAway 𝒮 (ιₛ (b a)) (ι_mem b a) one_pos).isIso_hom
  have hg : g.appLE (chart b a) ⊤ hpre =
      inv (Proj.awayToSection 𝒮 (ιₛ (b a))) ≫ (Scheme.ΓSpecIso _).inv := by
    rw [← hsec, IsIso.inv_hom_id_assoc]
  have hinj : Function.Injective (g.appLE (chart b a) ⊤ hpre) := by
    rw [hg]
    exact (ConcreteCategory.bijective_of_isIso _).injective
  apply hinj
  have hover : g ≫ ((ℙ) ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒮 (ιₛ (b a))))) := by
    rw [over_eq_projToSpec, awayι_projToSpec]
  have hcomp : ((ℙ) ↘ Spec (.of R)).appLE ⊤ (chart b a) le_top ≫ g.appLE (chart b a) ⊤ hpre =
      (g ≫ ((ℙ) ↘ Spec (.of R))).appLE ⊤ ⊤ (hpre.trans ((TopologicalSpace.Opens.map g.base).map
        (homOfLE (le_top : chart b a ≤ ⊤))).le) :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  rw [← ConcreteCategory.comp_apply, hsec, Scheme.baseRingToStructurePresheaf_app_eq_appLE,
    ← ConcreteCategory.comp_apply, Category.assoc, hcomp]
  have happ : ∀ {φ ψ : Spec (.of (Away 𝒮 (ιₛ (b a)))) ⟶ Spec (.of R)} (_ : φ = ψ)
      (e : ⊤ ≤ φ ⁻¹ᵁ ⊤), φ.appLE ⊤ ⊤ e = ψ.appTop := by
    rintro φ _ rfl _
    exact Scheme.Hom.appLE_eq_app φ
  rw [happ hover]
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (Away 𝒮 (ιₛ (b a)))))) r)

/-- The functions on the chart `D₊(b a)` form the polynomial ring in the ratios `b j / b a`,
`j ≠ a`, as an `R`-algebra. -/
private def chartAlgEquiv (a : Fin (n + 1)) :
    letI : Algebra R Γ(ℙ, chart b a) :=
      (((ℙ).baseRingToStructurePresheaf R).app (op (chart b a))).hom.toAlgebra
    MvPolynomial {j // j ≠ a} R ≃ₐ[R] Γ(ℙ, chart b a) :=
  letI : Algebra R Γ(ℙ, chart b a) :=
    (((ℙ).baseRingToStructurePresheaf R).app (op (chart b a))).hom.toAlgebra
  .ofCommutes ((b.symmetricAlgebraAwayEquiv a).symm.toRingEquiv.trans
    (Proj.basicOpenIsoAway 𝒮 (ιₛ (b a)) (ι_mem b a) one_pos).commRingCatIsoToRingEquiv)
    fun r ↦ by
      have h := (b.symmetricAlgebraAwayEquiv a).symm.commutes r
      rw [MvPolynomial.algebraMap_eq] at h
      exact (congrArg (Proj.awayToSection 𝒮 (ιₛ (b a))) h).trans
        (awayToSection_algebraMap b a r)

private theorem chartAlgEquiv_X (a : Fin (n + 1)) (j : {j // j ≠ a}) :
    b.chartAlgEquiv a (MvPolynomial.X j) = ratio b a j le_rfl := by
  rw [ratio, ← symmetricAlgebraAwayEquiv_symm_X]
  exact (ConcreteCategory.congr_hom ((ℙ).presheaf.map_id (op (chart b a))) _).symm

/-- The coordinates of the chart `D₊(b a)`, in the order `0, 1, …, a - 1` with `a` replaced by `0`,
that is the image of `m ↦ m + 1` under the transposition of `0` and `a`. -/
private def chartIndexEquiv (a : Fin (n + 1)) : Fin n ≃ {j // j ≠ a} :=
  (finSuccAboveEquiv 0).trans ((Equiv.swap 0 a).subtypeEquiv fun j ↦ by
    simp [Equiv.swap_apply_eq_iff])

private theorem coe_chartIndexEquiv (a : Fin (n + 1)) (m : Fin n) :
    (chartIndexEquiv a m : Fin (n + 1)) = Equiv.swap 0 a m.succ := by
  simp [chartIndexEquiv, finSuccAboveEquiv_apply]

/-- The differentials of the coordinate ratios form a basis of the differentials on the chart
`D₊(b a)`, in the order of `chartIndexEquiv`. -/
private def chartDifferentialBasis (a : Fin (n + 1)) :
    Module.Basis (Fin n) Γ(ℙ, chart b a) Γ((ℙ).relativeDifferentials R, chart b a) := by
  let S := Γ(ℙ, chart b a)
  let A := MvPolynomial {j // j ≠ a} R
  letI : Algebra R S := (((ℙ).baseRingToStructurePresheaf R).app (op (chart b a))).hom.toAlgebra
  let e := b.chartAlgEquiv a
  letI : Algebra A S := e.toAlgHom.toAlgebra
  haveI : IsScalarTower R A S := IsScalarTower.of_algHom e.toAlgHom
  let e' : A ≃ₐ[A] S := AlgEquiv.ofCommutes e.toRingEquiv (fun _ ↦ rfl)
  haveI : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_equiv e'
  exact (((KaehlerDifferential.mvPolynomialBasis R {j // j ≠ a}).baseChange S).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A S ≪≫ₗ
      relativeDifferentialsSectionsEquiv R ℙ ⟨chart b a, isAffineOpen_chart b a⟩)).reindex
        (chartIndexEquiv a).symm

private theorem chartDifferentialBasis_apply (a : Fin (n + 1)) (m : Fin n) :
    b.chartDifferentialBasis a m =
      ((ℙ).universalDerivation R).d (ratio b a (Equiv.swap 0 a m.succ) le_rfl) := by
  simp only [chartDifferentialBasis, Module.Basis.reindex_apply, Module.Basis.map_apply,
    Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    LinearEquiv.trans_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, RingHom.algebraMap_toAlgebra,
    Equiv.symm_symm]
  let S := Γ(ℙ, chart b a)
  let : Algebra R S := (((ℙ).baseRingToStructurePresheaf R).app (op (chart b a))).hom.toAlgebra
  have hx : b.chartAlgEquiv a (MvPolynomial.X (chartIndexEquiv a m)) =
      ratio b a (Equiv.swap 0 a m.succ) le_rfl := by
    rw [chartAlgEquiv_X, coe_chartIndexEquiv]
  exact (congrArg (relativeDifferentialsSectionsEquiv R ℙ ⟨chart b a, isAffineOpen_chart b a⟩)
    (one_smul S (KaehlerDifferential.D R S _))).trans
      ((relativeDifferentialsSectionsEquiv_D R ℙ ⟨chart b a, isAffineOpen_chart b a⟩ _).trans
        (congrArg ((ℙ).universalDerivation R).d hx))

local notation "Ωₙ" => Functor.obj (SheafOfModules.exteriorPower (Scheme.sheaf ℙ) n)
  (Scheme.relativeDifferentials R ℙ)
local notation "𝒪ₙ" => Proj.twistingSheaf 𝒮 (-((n : ℤ) + 1))

/-- The map `⋀ⁿ Γ(V, Ω_{ℙ/R}) → Γ(V, Ωⁿ_{ℙ/R})`: the sheafification unit of the sectionwise
exterior power. -/
private def wedgeSections (V : (ℙ).Opens) :
    (PresheafOfModulesOfCommRing.obj (R := (ℙ).presheaf)
        ((ℙ).relativeDifferentials R).val (op V)).exteriorPower n ⟶
      (Scheme.Modules.sectionsFunctor V).obj Ωₙ :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 (ℙ).ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := (ℙ).presheaf) n).obj
        ((ℙ).relativeDifferentials R).val)).app' (op V) ≫
    (Scheme.Modules.sectionsFunctor V).map
      (SheafOfModules.exteriorPowerIso n ((ℙ).relativeDifferentials R)).inv

/-- On an affine open, the wedge map from the exterior power of the sections is bijective. -/
private theorem bijective_wedgeSections {V : (ℙ).Opens} (hV : IsAffineOpen V) :
    Function.Bijective (wedgeSections (R := R) (M := M) (n := n) V) := by
  refine (ConcreteCategory.bijective_of_isIso ((Scheme.Modules.sectionsFunctor V).mapIso
    (SheafOfModules.exteriorPowerIso n ((ℙ).relativeDifferentials R)).symm).hom).comp ?_
  exact hV.bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule _
    fun f ↦ ((ℙ).relativeDifferentials R).isLocalizedModule_exteriorPower_map_basicOpen hV f n

/-- The signed wedge of the differentials of the affine coordinates of the chart `D₊(b a)`,
restricted to an open contained in it. -/
private def chartForm (a : Fin (n + 1)) {V : (ℙ).Opens} (h : V ≤ chart b a) : Γ(Ωₙ, V) :=
  chartSign a • ((ℙ).relativeDifferentials R).exteriorPowerAlternatingMap (R := (ℙ).sheaf) n (op V)
    (fun m ↦ ((ℙ).universalDerivation R).d (ratio b a (chartCoord a m) h))

private theorem res_chartForm (a : Fin (n + 1)) {V W : (ℙ).Opens} (f : W ⟶ V)
    (h : V ≤ chart b a) :
    (Ωₙ).val.map f.op (chartForm b a h) = chartForm b a (f.le.trans h) := by
  let F := (ℙ).relativeDifferentials R
  let x (m : Fin n) := ((ℙ).universalDerivation R).d (ratio b a (chartCoord a m) h)
  refine (map_zsmul ((Ωₙ).val.map f.op).hom (chartSign a) _).trans
    (congrArg (chartSign a • ·) ?_)
  refine (congrArg ((Ωₙ).val.map f.op)
    (F.exteriorPowerAlternatingMap_apply (R := (ℙ).sheaf) n (op V) x)).trans ?_
  refine (F.exteriorPower_obj_map_mk (R := (ℙ).sheaf) f.op x).trans ?_
  refine (congrArg (F.exteriorPowerMk (R := (ℙ).sheaf) (op W)) (funext fun m ↦ ?_)).trans
    (F.exteriorPowerAlternatingMap_apply (R := (ℙ).sheaf) n (op W) _).symm
  exact (((ℙ).universalDerivation R).d_map f.op _).symm.trans
    (congrArg ((ℙ).universalDerivation R).d (res_ratio b a _ f h))

/-- Changing the chart from `D₊(b c)` to `D₊(b a)` multiplies the standard top form by the
`(n + 1)`-st power of the ratio `b c / b a`. -/
private theorem chartForm_transition (a c : Fin (n + 1)) {V : (ℙ).Opens}
    (ha : V ≤ chart b a) (hc : V ≤ chart b c) :
    chartForm b a ha = ratio b a c ha ^ (n + 1) • chartForm b c hc := by
  by_cases hac : a = c
  · subst hac
    rw [ratio_self, one_pow, one_smul]
  let D := (ℙ).universalDerivation R
  have hu : ratio b a c ha * ratio b c a hc = 1 := by
    rw [ratio_mul, ratio_self]
  refine wedge_transition
    (((ℙ).relativeDifferentials R).exteriorPowerAlternatingMap (R := (ℙ).sheaf) n (op V))
    hac (fun k ↦ ratio b a k ha) (fun k ↦ ratio b c k hc)
    (fun k ↦ D.d (ratio b a k ha)) (fun k ↦ D.d (ratio b c k hc)) (fun k ↦ ?_) ?_ hu
    (ratio_self b c hc) (by rw [ratio_self]; exact D.d_one _)
  · exact (congrArg D.d (ratio_mul b a c k ha hc).symm).trans (D.d_mul _ _)
  · exact (D.d_mul _ _).symm.trans ((congrArg D.d hu).trans (D.d_one _))

/-- The chart morphism `𝒪(-n-1) ⟶ Ωⁿ` on `D₊(b a)`, sending the standard generator to the
standard top form. -/
private def fromTwistLocal (a : Fin (n + 1)) : (𝒪ₙ).over (chart b a) ⟶ (Ωₙ).over (chart b a) :=
  Proj.twistingSheaf.chartHom _ (ιₛ (b a)) (ι_mem b a) (chart b a) le_rfl (chartForm b a le_rfl)

private theorem fromTwistLocal_app (a : Fin (n + 1)) {V : (ℙ).Opens} (h : V ≤ chart b a)
    (m : Γ(𝒪ₙ, V)) :
    (fromTwistLocal b a).val.app (op (Over.mk (homOfLE h))) m =
      (Proj.twistingSheaf.chartSectionsLinearEquiv _ (ιₛ (b a)) (ι_mem b a) V h).symm m •
        chartForm b a h := by
  refine (Proj.twistingSheaf.chartHom_app _ _ _ _ _ _ (Over.mk (homOfLE h)) m).trans ?_
  exact congrArg (_ • ·) (res_chartForm b a (homOfLE h) le_rfl)

private theorem fromTwistLocal_compatible (a c : Fin (n + 1)) (V : (ℙ).Opens)
    (ha : V ≤ chart b a) (hc : V ≤ chart b c) (m : Γ(𝒪ₙ, V)) :
    (fromTwistLocal b a).val.app (op (Over.mk (homOfLE ha))) m =
      (fromTwistLocal b c).val.app (op (Over.mk (homOfLE hc))) m := by
  rw [fromTwistLocal_app, fromTwistLocal_app]
  let ea := Proj.twistingSheaf.chartSectionsLinearEquiv (-((n : ℤ) + 1)) (ιₛ (b a)) (ι_mem b a) V ha
  let ec := Proj.twistingSheaf.chartSectionsLinearEquiv (-((n : ℤ) + 1)) (ιₛ (b c)) (ι_mem b c) V hc
  -- The standard generators of `𝒪(-n-1)` change by the same power of the ratio as the forms.
  have hgen : Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (ιₛ (b a)) (ι_mem b a) V ha =
      ratio b a c ha ^ (n + 1) •
        Proj.twistingSheaf.chartGenerator (-((n : ℤ) + 1)) (ιₛ (b c)) (ι_mem b c) V hc := by
    have h := Proj.twistingSheaf.chartGenerator_neg_transition (n + 1) (ι_mem b a) (ι_mem b c)
      V ha hc
    rw [← awayLinearMap_apply] at h
    exact h
  have hm : ec.symm m = ea.symm m * ratio b a c ha ^ (n + 1) := by
    apply ec.injective
    rw [ec.apply_symm_apply, Proj.twistingSheaf.chartSectionsLinearEquiv_apply, mul_smul, ← hgen,
      ← Proj.twistingSheaf.chartSectionsLinearEquiv_apply, ea.apply_symm_apply]
  rw [hm, mul_smul, ← chartForm_transition]

/-- The morphism `𝒪(-n-1) ⟶ Ωⁿ` glued from the chart morphisms. -/
private def fromTwist : (𝒪ₙ : (ℙ).Modules) ⟶ Ωₙ :=
  SheafOfModules.glueOfOpenCover (X := (ℙ).toTopCat) (ι := Fin (n + 1)) (𝒪ₙ : (ℙ).Modules) Ωₙ
    (chart b) (iSup_chart b) (fromTwistLocal b) (fromTwistLocal_compatible b)

private theorem fromTwist_app (a : Fin (n + 1)) {V : (ℙ).Opens} (h : V ≤ chart b a)
    (m : Γ(𝒪ₙ, V)) :
    (fromTwist b).app V m =
      (Proj.twistingSheaf.chartSectionsLinearEquiv _ (ιₛ (b a)) (ι_mem b a) V h).symm m •
        chartForm b a h :=
  (SheafOfModules.glueOfOpenCover_app (X := (ℙ).toTopCat) (ι := Fin (n + 1))
    (𝒪ₙ : (ℙ).Modules) Ωₙ (chart b) (iSup_chart b) (fromTwistLocal b)
    (fromTwistLocal_compatible b) a V h m).trans (fromTwistLocal_app b a h m)

/-- Multiplication by the sign of a chart is bijective. -/
private theorem bijective_chartSign_smul {A : Type*} [AddCommGroup A] (a : Fin (n + 1)) :
    Function.Bijective fun x : A ↦ chartSign a • x := by
  refine Function.Involutive.bijective fun x ↦ ?_
  rw [smul_smul]
  unfold chartSign
  split_ifs <;> simp

/-- On the chart `D₊(b a)`, the functions are the multiples of the standard top form. -/
private theorem bijective_smul_chartForm (a : Fin (n + 1)) :
    Function.Bijective fun s : Γ(ℙ, chart b a) ↦ s • chartForm b a le_rfl := by
  let B := b.chartDifferentialBasis a
  let e := B.exteriorPowerTopEquiv.symm
  let W := (wedgeSections (R := R) (M := M) (n := n) (chart b a)).hom
  have hform : chartForm b a le_rfl = chartSign a • W (exteriorPower.ιMulti _ n B) := by
    rw [chartForm]
    congr 1
    let F := (ℙ).relativeDifferentials R
    let U := op (chart b a)
    refine (congrArg (F.exteriorPowerAlternatingMap (R := (ℙ).sheaf) n U)
      (funext fun m ↦ (b.chartDifferentialBasis_apply a m).symm)).trans ?_
    exact (F.exteriorPowerAlternatingMap_apply (R := (ℙ).sheaf) n U B).trans
      (F.exteriorPowerMk_def (R := (ℙ).sheaf) U B)
  have hcomp (s : Γ(ℙ, chart b a)) : s • chartForm b a le_rfl = chartSign a • W (e s) := by
    -- `rw` cannot see through the two presentations of the sections of `Ωⁿ`.
    exact (congrArg (s • ·) hform).trans
      ((map_zsmul (DistribSMul.toAddMonoidHom Γ(Ωₙ, chart b a) s) (chartSign a) _).trans
      (congrArg (chartSign a • ·) ((map_smul W s _).symm.trans
        (congrArg W (B.exteriorPowerTopEquiv_symm_apply s).symm))))
  rw [funext hcomp]
  exact (bijective_chartSign_smul a).comp
    ((bijective_wedgeSections (isAffineOpen_chart b a)).comp e.bijective)

private instance isIso_fromTwist : IsIso (fromTwist b) := by
  have : Module.Free R M := Module.Free.of_basis b
  have : Module.Finite R M := Module.Finite.of_basis b
  have : (Ωₙ).IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.differentialForms_obj R ℙ n).trans
      (differentialForms_def R ℙ n)) ▸ inferInstanceAs
        ((FiniteLocallyFreeSheaf.differentialForms R ℙ n).obj.IsQuasicoherent)
  refine Scheme.Modules.Hom.isIso_of_bijective_app (fromTwist b) (isAffineOpen_chart b)
    (iSup_chart b) fun a ↦ ?_
  have h := (bijective_smul_chartForm b a).comp
    (Proj.twistingSheaf.chartSectionsLinearEquiv (-((n : ℤ) + 1)) (ιₛ (b a)) (ι_mem b a)
      (chart b a) le_rfl).symm.bijective
  exact (funext (fromTwist_app b a le_rfl)) ▸ h

/-- **Top differential forms on projective space.** Let `b` be a basis of a module `M` of rank
`n + 1` over a commutative ring `R`. On the projective space `ℙ = Proj (Sym M)` of relative
dimension `n` over `R`, the `n`-th exterior power of the sheaf `Ω_{ℙ/R}` of relative differentials
is the twisting sheaf `𝒪(-n-1)`.

The isomorphism depends on `b`: its inverse sends the standard generator `(b a)^{-n-1}` of
`𝒪(-n-1)` on the chart `D₊(b a)` to `±` the wedge of the differentials of the affine coordinates
`b j / b a` (`exteriorPowerRelativeDifferentialsIso_inv_app_chartGenerator`). -/
def exteriorPowerRelativeDifferentialsIso :
    (Ωₙ : (ℙ).Modules) ≅ Proj.twistingSheaf 𝒮 (-((n : ℤ) + 1)) :=
  (asIso (fromTwist b)).symm

/-- On an open contained in the chart `D₊(b a)`, the inverse of
`exteriorPowerRelativeDifferentialsIso` sends the standard generator of `𝒪(-n-1)` to the wedge
`± d(b j₁ / b a) ∧ ⋯ ∧ d(b jₙ / b a)` of the affine coordinates of the chart, taken in the order
`jₘ = swap 0 a (m + 1)`, with the sign `+` on the chart `D₊(b 0)` and `-` on the others. -/
@[simp]
theorem exteriorPowerRelativeDifferentialsIso_inv_app_chartGenerator (a : Fin (n + 1))
    {V : (ℙ).Opens} (h : V ≤ Proj.basicOpen 𝒮 (ιₛ (b a))) :
    (b.exteriorPowerRelativeDifferentialsIso).inv.app V
        (Proj.twistingSheaf.chartGenerator _ (ιₛ (b a))
          (ι_mem_homogeneousSubmodule R M (b a)) V h) =
      (if a = 0 then (1 : ℤ) else -1) •
        (Scheme.relativeDifferentials R ℙ).exteriorPowerMk (R := (ℙ).sheaf) (op V)
          (fun m ↦ ((ℙ).universalDerivation R).d ((ℙ).presheaf.map (homOfLE h).op
            (Proj.awayToSection 𝒮 (ιₛ (b a))
              (awayLinearMap R (b a) (b (Equiv.swap 0 a m.succ)))))) := by
  refine (fromTwist_app b a h _).trans ?_
  rw [← Proj.twistingSheaf.chartSectionsLinearEquiv_one, LinearEquiv.symm_apply_apply, one_smul]
  exact congrArg (_ • ·) (SheafOfModules.exteriorPowerAlternatingMap_apply (R := (ℙ).sheaf)
    ((ℙ).relativeDifferentials R) n (op V) _)

/-- **The canonical sheaf of projective space.** For a basis `b` of a module `M` of rank `n + 1`
over a commutative ring `R`, the sheaf `Ωⁿ_{ℙ/R}` of top-degree relative differential forms on
`ℙ = Proj (Sym M)` is the twisting sheaf `𝒪(-n-1)`. This is
`exteriorPowerRelativeDifferentialsIso` read through `differentialForms_def`. -/
def differentialFormsIsoTwistingSheaf :
    differentialForms R ((ℙ) ↘ Spec (.of R)) n ≅ Proj.twistingSheaf 𝒮 (-((n : ℤ) + 1)) :=
  eqToIso (differentialForms_def R ℙ n) ≪≫ b.exteriorPowerRelativeDifferentialsIso

/-- `differentialFormsIsoTwistingSheaf` is `exteriorPowerRelativeDifferentialsIso` read through
`differentialForms_def`. -/
theorem differentialFormsIsoTwistingSheaf_def :
    b.differentialFormsIsoTwistingSheaf =
      eqToIso (differentialForms_def R ℙ n) ≪≫ b.exteriorPowerRelativeDifferentialsIso :=
  (rfl)

include b in
/-- **The canonical class of projective space** is the class of `𝒪(-n-1)` in the Picard
group. -/
theorem mk_differentialForms
    (h : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible ℙ
      (differentialForms R ((ℙ) ↘ Spec (.of R)) n)) :
    LineBundleClass.mk ⟨_, h⟩ =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 (-((n : ℤ) + 1)), inferInstance⟩ :=
  LineBundleClass.mk_eq_mk_iff.mpr ⟨b.differentialFormsIsoTwistingSheaf⟩

/-- **The degree of the canonical class of projective space.** Over a field, under the
identification `Pic ℙ ≃ ℤ` by the twisting degree, the canonical class of `ℙ = Proj (Sym V)` with
`dim V = n + 1 ≥ 2` is `-(n + 1)`. -/
theorem picardTwistEquiv_mk_differentialForms {k V : Type u} [Field k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin (n + 1)) k V) (hV : 2 ≤ Module.finrank k V)
    (h : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj (homogeneousSubmodule k V))
      (differentialForms k (Proj (homogeneousSubmodule k V) ↘ Spec (.of k)) n)) :
    picardTwistEquiv hV (Additive.ofMul (LineBundleClass.mk ⟨_, h⟩)) = -((n : ℤ) + 1) := by
  rw [b.mk_differentialForms h, picardTwistEquiv_mk_twistingSheaf]

end Module.Basis

