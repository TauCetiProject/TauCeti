/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Dynamics.Annulus.InvariantRegion.Separation
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Covering.AddCircle
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Algebra.AddCircle
import TauCeti.Topology.Instances.AddCircle.Lift
import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.Order.OrderEmbedding

/-!
# Half-open annuli embedded in an annulus

Let `U` be an open subset of the annulus `AddCircle ℓ × Y`, where `ℓ ≠ 0` and `Y` is an interval of
`ℝ` with a least element `⊥` and no greatest element, and suppose that `U` is homeomorphic to the
half-open annulus `AddCircle ℓ × [0, 1)`. Then the homeomorphism matches the two boundary circles,
so `U` contains the boundary circle `y = ⊥`
(`TauCeti.mk_bot_mem_of_homeomorph_halfOpenAnnulus`), by invariance of domain. It therefore has
degree `±1` on the circle factor, and lifts to a homeomorphism of the strip `ℝ × [0, 1)` onto the
preimage of `U` in `ℝ × Y` (`TauCeti.exists_isOpenEmbedding_lift_halfOpenAnnulus`). In particular
this preimage is simply connected, and, if `U` contains no whole vertical, the verticals separate it
(`TauCeti.isVerticalRegion_of_homeomorph_halfOpenAnnulus`). This is how the topological hypothesis
on `U` enters Birkhoff's theorem on invariant regions.
-/

public section

open Function Set Topology

namespace TauCeti

variable {Y : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y] [OrderBot Y]
  [NoMaxOrder Y] {j : Y ↪o ℝ} {ℓ : ℝ} {U : Set (AddCircle ℓ × Y)}

/-- The map `(θ, s) ↦ (1 + s) exp(2πiθ/ℓ)` of the half-open annulus `AddCircle ℓ × [0, 1)` to the
plane. -/
private noncomputable def halfOpenPolar (ℓ : ℝ) (z : AddCircle ℓ × Ico (0 : ℝ) 1) : ℂ :=
  ((1 + z.2 : ℝ) : ℂ) * (AddCircle.toCircle z.1 : ℂ)

private theorem norm_halfOpenPolar (z : AddCircle ℓ × Ico (0 : ℝ) 1) :
    ‖halfOpenPolar ℓ z‖ = 1 + z.2 := by
  rw [halfOpenPolar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [z.2.property.1])]

private theorem continuous_halfOpenPolar : Continuous (halfOpenPolar ℓ) := by
  unfold halfOpenPolar
  have := AddCircle.continuous_toCircle (T := ℓ)
  fun_prop

private theorem injective_halfOpenPolar (hℓ : ℓ ≠ 0) : Injective (halfOpenPolar ℓ) := by
  intro z w h
  have h₂ : (z.2 : ℝ) = w.2 := by
    have := congrArg norm h
    rw [norm_halfOpenPolar, norm_halfOpenPolar] at this
    linarith
  refine Prod.ext (AddCircle.injective_toCircle hℓ (Circle.ext ?_)) (Subtype.ext h₂)
  have h0 : ((1 + z.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [z.2.property.1])
  rw [halfOpenPolar, halfOpenPolar, ← h₂] at h
  exact mul_left_cancel₀ h0 h

/-- Every interior point of an open subset `U` of the annulus is in the image of a continuous
injective map from an open subset of the plane to `U`. -/
private theorem exists_opens_mem_range (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0) (hU : IsOpen U)
    (u : U) (hu : (u : AddCircle ℓ × Y).2 ≠ ⊥) :
    ∃ (D : TopologicalSpace.Opens (ℝ × ℝ)) (f : D → U),
      Continuous f ∧ Injective f ∧ u ∈ range f := by
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (u : AddCircle ℓ × Y).1
  obtain ⟨b, hb⟩ := exists_gt (u : AddCircle ℓ × Y).2
  have hℓ' : 0 < |ℓ| := abs_pos.2 hℓ
  -- The map is `(x, t) ↦ (x mod ℓ, j⁻¹ t)` on a box of width `|ℓ|`.
  set B : Set (ℝ × ℝ) := Ioo (x₀ - |ℓ| / 2) (x₀ + |ℓ| / 2) ×ˢ Ioo (j ⊥) (j b)
  set σ : ℝ × ℝ → AddCircle ℓ × Y := fun v ↦ (v.1, invFun j v.2)
  have hjinv {v : ℝ × ℝ} (hv : v ∈ B) : j (invFun j v.2) = v.2 :=
    invFun_eq (hj.out (mem_range_self _) (mem_range_self _) (Ioo_subset_Icc_self hv.2))
  have hσc : ContinuousOn σ B := by
    refine ContinuousOn.prodMk (by fun_prop) ?_
    exact (j.isEmbedding_of_ordConnected hj).isInducing.continuousOn_iff.2
      (continuousOn_snd.congr fun v hv ↦ hjinv hv)
  have hσi : InjOn σ B := by
    intro v hv w hw h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine Prod.ext ?_ (by rw [← hjinv hv, h₂, hjinv hw])
    obtain ⟨k, hk⟩ := AddCircle.coe_eq_coe_iff_exists_zsmul.1 h₁
    rw [zsmul_eq_mul] at hk
    have h3 : |(k : ℝ) * ℓ| < 1 * |ℓ| := by
      rw [abs_lt]
      constructor <;> linarith [hv.1.1, hv.1.2, hw.1.1, hw.1.2]
    rw [abs_mul] at h3
    have hk0 : k = 0 := by
      have := lt_of_mul_lt_mul_right h3 hℓ'.le
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast this
    simpa [hk0, sub_eq_zero, eq_comm] using hk
  have hσu : σ (x₀, j (u : AddCircle ℓ × Y).2) = u :=
    Prod.ext hx₀ (leftInverse_invFun j.injective _)
  refine ⟨⟨B ∩ σ ⁻¹' U, hσc.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo) hU⟩,
    fun v ↦ ⟨σ v, v.property.2⟩,
    (hσc.comp_continuous continuous_subtypeVal fun v ↦ v.property.1).subtype_mk _,
    fun v w h ↦ Subtype.ext (hσi v.property.1 w.property.1 (congrArg Subtype.val h)),
    ⟨(x₀, j (u : AddCircle ℓ × Y).2), ⟨⟨by linarith, by linarith⟩,
      j.strictMono (bot_lt_iff_ne_bot.2 hu), j.strictMono hb⟩, ?_⟩, Subtype.ext hσu⟩
  rw [mem_preimage, hσu]
  exact u.property

/-- A homeomorphism from a half-open annulus onto an open subset of `AddCircle ℓ × Y` maps the
boundary circle into the boundary circle, by invariance of domain. -/
private theorem snd_symm_apply_zero_eq_bot (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    (hU : IsOpen U) (e : U ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1) (θ : AddCircle ℓ) :
    (e.symm (θ, ⟨0, le_rfl, one_pos⟩) : AddCircle ℓ × Y).2 = ⊥ := by
  by_contra hne
  obtain ⟨D, f, hf, hfi, v, hv⟩ := exists_opens_mem_range hj hℓ hU _ hne
  have hopen : IsOpen (range fun v ↦ halfOpenPolar ℓ (e (f v))) :=
    ((continuous_halfOpenPolar.comp (e.continuous.comp hf)).isOpenEmbedding_of_injective
      (E := ℝ × ℝ) (F := ℂ) ((injective_halfOpenPolar hℓ).comp (e.injective.comp hfi))
      (by simp [Complex.finrank_real_complex])).isOpen_range
  -- This open set contains a point of the unit circle and avoids the open unit disc.
  have hsub : (range fun v ↦ halfOpenPolar ℓ (e (f v))) ⊆ (Metric.ball (0 : ℂ) 1)ᶜ := by
    rintro _ ⟨v, rfl⟩
    simpa [norm_halfOpenPolar] using (e (f v)).2.property.1
  have hint := interior_maximal hsub hopen ⟨v, rfl⟩
  rw [interior_compl, closure_ball _ one_ne_zero] at hint
  simp [hv, norm_halfOpenPolar] at hint

/-- The boundary circle of a half-open annulus embedded as an open subset of `AddCircle ℓ × Y` is
mapped homeomorphically onto the boundary circle. -/
private theorem exists_homeomorph_boundary (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    (hU : IsOpen U) (e : U ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1) :
    ∃ φ : AddCircle ℓ ≃ₜ AddCircle ℓ,
      ∀ θ, (e.symm (θ, ⟨0, le_rfl, one_pos⟩) : AddCircle ℓ × Y) = (φ θ, ⊥) := by
  have hbot := snd_symm_apply_zero_eq_bot hj hℓ hU e
  set φ : AddCircle ℓ → AddCircle ℓ := fun θ ↦
    (e.symm (θ, ⟨0, le_rfl, one_pos⟩) : AddCircle ℓ × Y).1
  have hφ : Continuous φ := by fun_prop
  have hφi : Injective φ := by
    intro θ θ' h
    have := e.symm.injective (Subtype.ext (Prod.ext h ((hbot θ).trans (hbot θ').symm)))
    exact congrArg Prod.fst this
  let c := AddCircle.homeomorphCircle hℓ
  have : CompactSpace (AddCircle ℓ) := c.symm.compactSpace
  have hs : Surjective (c ∘ φ ∘ c.symm) :=
    (c.continuous.comp (hφ.comp c.symm.continuous)).surjective_of_injective
      (E := EuclideanSpace ℝ (Fin 1)) (F := EuclideanSpace ℝ (Fin 1))
      (c.injective.comp (hφi.comp c.symm.injective)) rfl
  have hφs : Surjective φ := by
    intro θ
    obtain ⟨z, hz⟩ := hs (c θ)
    exact ⟨c.symm z, c.injective hz⟩
  exact ⟨hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩), fun θ ↦
    Prod.ext rfl (hbot θ)⟩

/-- An open subset of the annulus `AddCircle ℓ × Y` homeomorphic to the half-open annulus
`AddCircle ℓ × [0, 1)` contains the boundary circle. -/
theorem mk_bot_mem_of_homeomorph_halfOpenAnnulus (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    (hU : IsOpen U) (e : U ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1) (θ : AddCircle ℓ) : (θ, ⊥) ∈ U := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_boundary hj hℓ hU e
  have h := (e.symm (φ.symm θ, ⟨0, le_rfl, one_pos⟩)).property
  rwa [hφ, φ.apply_symm_apply] at h

/-- A homeomorphism `H` of the annulus `AddCircle ℓ × Y` that maps onto itself an open subset
homeomorphic to the half-open annulus `AddCircle ℓ × [0, 1)` preserves the boundary circle. -/
theorem snd_apply_bot_of_homeomorph_halfOpenAnnulus (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    (hU : IsOpen U) (e : U ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1)
    {H : AddCircle ℓ × Y ≃ₜ AddCircle ℓ × Y} (hHU : H '' U = U) (θ : AddCircle ℓ) :
    (H (θ, ⊥)).2 = ⊥ := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_boundary hj hℓ hU e
  let H' : U ≃ₜ U := (H.image U).trans (Homeomorph.setCongr hHU)
  have hH' (u : U) : (H' u : AddCircle ℓ × Y) = H u := rfl
  have h := snd_symm_apply_zero_eq_bot hj hℓ hU (H'.symm.trans e) (φ.symm θ)
  rwa [Homeomorph.symm_trans_apply, Homeomorph.symm_symm, hH', hφ, φ.apply_symm_apply] at h

/-- The composite of the inverse of a homeomorphism `e` from `U` onto a half-open annulus with the
covering of the latter by the strip `ℝ × [0, 1)` lifts to a continuous map to the strip `ℝ × Y`,
which commutes with the deck translation up to a sign. -/
private theorem exists_continuous_lift (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    (hU : IsOpen U) (e : U ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1) :
    ∃ (g : ℝ × Ico (0 : ℝ) 1 → ℝ × Y) (k : ℤ), Continuous g ∧ k * k = 1 ∧
      (∀ z, Prod.map ((↑) : ℝ → AddCircle ℓ) id (g z) = e.symm (Prod.map (↑) id z)) ∧
      ∀ (n : ℤ) (x : ℝ) (s : Ico (0 : ℝ) 1),
        g (x + n * ℓ, s) = ((g (x, s)).1 + n * (k * ℓ), (g (x, s)).2) := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_boundary hj hℓ hU e
  have : ContractibleSpace (Ico (0 : ℝ) 1) := (convex_Ico 0 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (Ico (0 : ℝ) 1) := (convex_Ico 0 1).locallyPathConnectedSpace
  set E : ℝ × Ico (0 : ℝ) 1 → AddCircle ℓ × Y := fun z ↦ e.symm (Prod.map (↑) id z)
  have hE : Continuous E := by
    have : Continuous ((↑) : ℝ → AddCircle ℓ) := AddCircle.continuous_mk' ℓ
    fun_prop
  obtain ⟨g, hg⟩ := AddCircle.exists_continuousMap_lift (T := ℓ) ⟨fun z ↦ (E z).1, by fun_prop⟩
  have hEper (z : ℝ × Ico (0 : ℝ) 1) : E (z.1 + ℓ, z.2) = E z := by simp [E, Prod.map]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ z : ℝ × Ico (0 : ℝ) 1, g (z.1 + ℓ, z.2) = g z + k * ℓ :=
    AddCircle.exists_int_forall_eq_add_mul_of_lift (by fun_prop) g.continuous fun z ↦ by
      rw [hg, hg]
      exact congrArg Prod.fst (hEper z)
  -- On the boundary circle `g` lifts a homeomorphism of the circle, so it has degree `±1`.
  have hk1 : k * k = 1 := by
    have hφF (x : ℝ) : φ x = (g (x, ⟨0, le_rfl, one_pos⟩) : ℝ) := by
      rw [hg]
      exact (congrArg Prod.fst (hφ x)).symm
    have hk0 := hk (0, ⟨0, le_rfl, one_pos⟩)
    rcases AddCircle.strictMono_or_strictAnti_of_lift (by fun_prop) hφF with h | h
    · have h' : (k : ℝ) * ℓ = 1 * ℓ := by linarith [h.2 0]
      have : (k : ℝ) = 1 := mul_right_cancel₀ hℓ h'
      exact_mod_cast (by rw [this, one_mul] : (k : ℝ) * k = 1)
    · have h' : (k : ℝ) * ℓ = -1 * ℓ := by linarith [h.2 0]
      have : (k : ℝ) = -1 := mul_right_cancel₀ hℓ h'
      exact_mod_cast (by rw [this]; norm_num : (k : ℝ) * k = 1)
  refine ⟨fun z ↦ (g z, (E z).2), k, by fun_prop, hk1, fun z ↦ Prod.ext (hg z) rfl,
    fun n x s ↦ Prod.ext
      (AddCircle.lift_add_int_mul (F := fun x ↦ g (x, s)) (fun x ↦ hk (x, s)) x n) ?_⟩
  exact congrArg (fun z ↦ (e.symm z : AddCircle ℓ × Y).2) (Prod.ext (by simp) rfl)

/-- **Lifting a half-open annulus.** A homeomorphism of the half-open annulus `AddCircle ℓ × [0, 1)`
onto an open subset `U` of `AddCircle ℓ × Y` lifts to an open embedding of the strip `ℝ × [0, 1)`
whose range is the preimage of `U` in the strip `ℝ × Y`. -/
theorem exists_isOpenEmbedding_lift_halfOpenAnnulus (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    (hU : IsOpen U) (e : U ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1) :
    ∃ g : ℝ × Ico (0 : ℝ) 1 → ℝ × Y, IsOpenEmbedding g ∧
      range g = Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U ∧
      ∀ z, Prod.map ((↑) : ℝ → AddCircle ℓ) id (g z) = e.symm (Prod.map (↑) id z) := by
  obtain ⟨g, k, hg, hkk, hlift, hdeck⟩ := exists_continuous_lift hj hℓ hU e
  have hkk' : (k : ℝ) * k = 1 := by exact_mod_cast hkk
  have hinj : Injective g := by
    rintro ⟨x, s⟩ ⟨x', s'⟩ h
    have hzw := e.symm.injective (Subtype.ext ((hlift _).symm.trans ((congrArg _ h).trans
      (hlift _))))
    obtain ⟨n, hn⟩ := AddCircle.coe_eq_coe_iff_exists_zsmul.1 (congrArg Prod.fst hzw).symm
    obtain rfl : s = s' := congrArg Prod.snd hzw
    rw [zsmul_eq_mul] at hn
    obtain rfl : x' = x + n * ℓ := by linarith
    have h₁ := congrArg Prod.fst h
    rw [hdeck n x s] at h₁
    have hn0 : (n : ℝ) * (k * ℓ) = 0 := by simpa using h₁
    have : (n : ℝ) * ℓ = 0 := by linear_combination (k : ℝ) * hn0 - n * ℓ * hkk'
    rw [this, add_zero]
  have hrange : range g = Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U := by
    refine Subset.antisymm ?_ fun p hp ↦ ?_
    · rintro _ ⟨z, rfl⟩
      rw [mem_preimage, hlift]
      exact (e.symm _).property
    obtain ⟨⟨θ, s⟩, hz⟩ := e.symm.surjective ⟨_, hp⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hz' := (hlift (x, s)).trans (congrArg Subtype.val hz)
    obtain ⟨n, hn⟩ := AddCircle.coe_eq_coe_iff_exists_zsmul.1 (congrArg Prod.fst hz')
    have h₂ : (g (x, s)).2 = p.2 := (Prod.ext_iff.1 hz').2
    rw [zsmul_eq_mul] at hn
    refine ⟨(x + (-n * k : ℤ) * ℓ, s), ?_⟩
    rw [hdeck]
    refine Prod.ext ?_ h₂
    push_cast
    linear_combination -hn - (n : ℝ) * ℓ * hkk'
  have hcoe : IsLocalHomeomorph (Prod.map ((↑) : ℝ → AddCircle ℓ) (id : Y → Y)) :=
    (AddCircle.isLocalHomeomorph_coe ℓ).prodMap (Homeomorph.refl _).isLocalHomeomorph
  have hcomp : IsLocalHomeomorph (Prod.map ((↑) : ℝ → AddCircle ℓ) (id : Y → Y) ∘ g) := by
    rw [show Prod.map ((↑) : ℝ → AddCircle ℓ) (id : Y → Y) ∘ g = _ from funext hlift]
    exact hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp (e.symm.isLocalHomeomorph.comp
      ((AddCircle.isLocalHomeomorph_coe ℓ).prodMap (Homeomorph.refl _).isLocalHomeomorph))
  exact ⟨g, (hcomp.of_comp hcoe hg).isOpenEmbedding_of_injective hinj, hrange, hlift⟩

/-- **Verticals separate a half-open annulus.** Let `U` be an open subset of `AddCircle ℓ × Y`
homeomorphic to `AddCircle ℓ × [0, 1)`, and suppose that no whole vertical lies in `U`. Then the
preimage of `U` in the strip `ℝ × Y` is a region with separating verticals. -/
theorem isVerticalRegion_of_homeomorph_halfOpenAnnulus (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0)
    (hU : IsOpen U) (e : U ≃ₜ AddCircle ℓ × Ico (0 : ℝ) 1) (hne : ∀ θ, ∃ y, (θ, y) ∉ U) :
    IsVerticalRegion (Prod.map ((↑) : ℝ → AddCircle ℓ) id ⁻¹' U) := by
  obtain ⟨g, hg, hrange, -⟩ := exists_isOpenEmbedding_lift_halfOpenAnnulus hj hℓ hU e
  have : ContractibleSpace (Ico (0 : ℝ) 1) := (convex_Ico 0 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (Ico (0 : ℝ) 1) := (convex_Ico 0 1).locallyPathConnectedSpace
  rw [← hrange]
  refine isVerticalRegion_of_hasContinuousLogOn hj hg.isOpen_range
    (isPreconnected_range hg.continuous) (fun x ↦ ?_) (fun x ↦ ?_) fun p hp ↦ ?_
  · rw [hrange]
    exact mk_bot_mem_of_homeomorph_halfOpenAnnulus hj hℓ hU e x
  · rw [hrange]
    exact hne x
  -- Take the logarithm on the simply connected strip `ℝ × [0, 1)`.
  obtain ⟨h, hh, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp (X := ℝ × Ico (0 : ℝ) 1)
    (U := univ) (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace isOpen_univ
    (((continuous_stripSub hj p).comp hg.continuous).continuousOn) (by
      rintro ⟨z, -, hz⟩
      exact hp ⟨z, stripSub_eq_zero_iff.1 hz⟩)
  have hinv {q : ℝ × Y} (hq : q ∈ range g) : g (invFun g q) = q := invFun_eq hq
  refine hasContinuousLogOn_iff.2 ⟨h ∘ invFun g, ?_, fun q hq ↦ ?_⟩
  · exact (continuousOn_univ.1 hh).comp_continuousOn
      (hg.isInducing.continuousOn_iff.2 (continuousOn_id.congr fun q hq ↦ hinv hq))
  · have := hexp (mem_univ (invFun g q))
    simpa [hinv hq] using this

end TauCeti
