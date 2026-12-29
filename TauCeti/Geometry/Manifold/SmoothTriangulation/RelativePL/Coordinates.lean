/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Lipschitz.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Geometric
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Refinement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph

/-!
# Error bounds in the original barycentric coordinates
-/

section

public section

noncomputable section

namespace TauCeti

variable {X₀ X₁ V : Type*}
  [PseudoMetricSpace X₀] [PseudoMetricSpace X₁] [NormedAddCommGroup V]

omit [PseudoMetricSpace X₀] [PseudoMetricSpace X₁] in
private theorem comparison_sub_eq (f₀ g₀ : X₀ → V) (f₁ g₁ : X₁ → V)
    (p : X₀ → X₁) (h : ∀ x, g₁ (p x) = g₀ x) (x : X₀) :
    f₁ (p x) - f₀ x = (f₁ (p x) - g₁ (p x)) + (g₀ x - f₀ x) := by
  rw [h x]
  abel

/-- Undoing the perturbation of the second parametrization keeps control of the comparison
error in the metric on the first domain. The comparison's Lipschitz constant is bounded
by the first upper and the second inverse Lipschitz constants. -/
theorem lip_comparison_error {f₀ g₀ : X₀ → V} {f₁ g₁ : X₁ → V}
    {p : X₀ → X₁} {L C δ₀ δ₁ : NNReal} (h : ∀ x, g₁ (p x) = g₀ x)
    (hg₀ : LipschitzWith L g₀) (hg₁ : AntilipschitzWith C g₁)
    (h₀ : LipschitzWith δ₀ fun x => g₀ x - f₀ x)
    (h₁ : LipschitzWith δ₁ fun x => f₁ x - g₁ x) :
    LipschitzWith (δ₁ * (C * L) + δ₀) (fun x => f₁ (p x) - f₀ x) := by
  have hp : LipschitzWith (C * L) p := LipschitzWith.of_dist_le_mul fun x y => by
    calc
      dist (p x) (p y) ≤ (C : ℝ) * dist (g₁ (p x)) (g₁ (p y)) := hg₁.le_mul_dist _ _
      _ = (C : ℝ) * dist (g₀ x) (g₀ y) := by rw [h x, h y]
      _ ≤ (C : ℝ) * ((L : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hg₀.dist_le_mul _ _) C.coe_nonneg
      _ = (↑(C * L) : ℝ) * dist x y := by push_cast; ring
  simpa only [comparison_sub_eq f₀ g₀ f₁ g₁ p h, Pi.add_apply, Function.comp_apply] using
    (h₁.comp hp).add h₀

end TauCeti

end

end

end

section

public section

open scoped NNReal

namespace TauCeti

variable {X₀ X₁ V : Type*} [PseudoMetricSpace X₀] [PseudoMetricSpace X₁] [NormedAddCommGroup V]

/-- A positive tolerance can be reduced so it stays within the original bound after
transport along either of two inverse coordinate bounds. -/
theorem exists_pos_scaled_coordinate_tolerance {ε : ℝ≥0} (hε : 0 < ε)
    (A B : ℝ) :
    ∃ η : ℝ≥0, 0 < η ∧ (η : ℝ) ≤ ε ∧ (η : ℝ) * A ≤ ε ∧ (η : ℝ) * B ≤ ε := by
  let H : ℝ≥0 := (max 1 (max A B)).toNNReal
  have h₁ : (1 : ℝ) ≤ max 1 (max A B) := le_max_left _ _
  have hH : (H : ℝ) = max 1 (max A B) := Real.coe_toNNReal _ (zero_le_one.trans h₁)
  have hH₁ : 1 ≤ (H : ℝ) := by rw [hH]; exact h₁
  have hHpos : 0 < H := by exact_mod_cast (zero_lt_one.trans_le hH₁)
  let η := ε / H
  have hηH : (η : ℝ) * H = ε := by
    exact_mod_cast (div_mul_cancel₀ ε hHpos.ne')
  have hscale {D : ℝ} (hD : D ≤ (H : ℝ)) : (η : ℝ) * D ≤ ε :=
    (mul_le_mul_of_nonneg_left hD η.coe_nonneg).trans_eq hηH
  refine ⟨η, div_pos hε hHpos, ?_, hscale ?_, hscale ?_⟩
  · simpa only [mul_one] using hscale hH₁
  · rw [hH]
    exact (le_max_left A B).trans (le_max_right _ _)
  · rw [hH]
    exact (le_max_right A B).trans (le_max_right _ _)

omit [PseudoMetricSpace X₀] in
private theorem antilipschitzWith_two_mul_of_sub {f₁ g₁ : X₁ → V} {H η : ℝ≥0}
    (hH : 0 < H) (hf₁ : AntilipschitzWith H f₁) (he₁ : LipschitzWith η (f₁ - g₁))
    (hη : η ≤ 1 / (2 * H)) : AntilipschitzWith (2 * H) g₁ := by
  let D := 2 * H
  have hmargin : D⁻¹ < H⁻¹ := inv_strictAnti₀ hH (lt_two_mul_self hH)
  have he₁' : LipschitzWith D⁻¹ (g₁ - f₁) := by
    simpa only [neg_sub] using (he₁.weaken (by simpa only [one_div] using hη)).neg
  have hgap : H⁻¹ - D⁻¹ = D⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_sub hmargin.le]
    push_cast
    dsimp [D]
    field_simp [ne_of_gt (show (0 : ℝ) < H from hH)]
    ring
  simpa only [hgap, inv_inv] using hf₁.add_sub_lipschitzWith he₁' hmargin

/-- When both parametrizations are perturbed by at most the prescribed tolerance,
replacing the perturbed target parametrization by the original one yields the required
uniform and Lipschitz errors on the original source. -/
theorem exists_undo_comparison_tolerance {f₀ : X₀ → V} {f₁ : X₁ → V} {L C ε : ℝ≥0}
    (hf₀ : LipschitzWith L f₀) (hf₁ : AntilipschitzWith C f₁) (hε : 0 < ε) :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ {g₀ : X₀ → V} {g₁ : X₁ → V} {p : X₀ → X₁},
      (∀ x, g₁ (p x) = g₀ x) →
      (∀ x, ‖g₀ x - f₀ x‖ ≤ η) → (∀ x, ‖f₁ x - g₁ x‖ ≤ η) →
      LipschitzWith η (g₀ - f₀) → LipschitzWith η (f₁ - g₁) →
      (∀ x, ‖f₁ (p x) - f₀ x‖ < ε) ∧
      ∃ d : ℝ≥0, d < ε ∧ LipschitzWith d (fun x => f₁ (p x) - f₀ x) := by
  let B := L + 1
  let H := C + 1
  let D := 2 * H
  let T := 2 * (D * B + 1)
  let η := min (1 / D) (min 1 (ε / T))
  have hD : 0 < D := by positivity
  have hT : 0 < T := by positivity
  have hη : 0 < η := lt_min (div_pos one_pos hD) (lt_min one_pos (div_pos hε hT))
  have hηD : η ≤ 1 / D := min_le_left _ _
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηT : η ≤ ε / T := (min_le_right _ _).trans (min_le_right _ _)
  have hscale : η * T ≤ ε := (le_div_iff₀ hT).1 hηT
  have hsmall : η * (D * B + 1) < ε := by
    have he : (0 : ℝ) < ε := by exact_mod_cast hε
    have h : (η : ℝ) * (2 * ((D : ℝ) * B + 1)) ≤ ε := by exact_mod_cast hscale
    exact_mod_cast (show (η : ℝ) * ((D : ℝ) * B + 1) < ε by nlinarith)
  refine ⟨η, hη, fun {g₀ g₁ p} hp h₀ h₁ he₀ he₁ => ?_⟩
  have hg₀ : LipschitzWith B g₀ := by
    have hsum : (g₀ - f₀) + f₀ = g₀ := sub_add_cancel _ _
    rw [← hsum]
    apply (he₀.add hf₀).weaken
    calc
      η + L ≤ 1 + L := add_le_add_left hη1 L
      _ = B := add_comm 1 L
  have hf₁' : AntilipschitzWith H f₁ := AntilipschitzWith.of_le_mul_dist fun x y =>
    (hf₁.le_mul_dist x y).trans
      (mul_le_mul_of_nonneg_right (by dsimp [H]; linarith) dist_nonneg)
  have hg₁ : AntilipschitzWith D g₁ :=
    antilipschitzWith_two_mul_of_sub (by positivity) hf₁' he₁ hηD
  have hnorm : ∀ x, ‖f₁ (p x) - f₀ x‖ < ε := by
    intro x
    have he : (2 : ℝ) * η < ε := by
      have h : (η : ℝ) * (2 * ((D : ℝ) * B + 1)) ≤ ε := by exact_mod_cast hscale
      have hpos : (0 : ℝ) < (η : ℝ) * ((D : ℝ) * B) := by positivity
      nlinarith
    rw [comparison_sub_eq f₀ g₀ f₁ g₁ p hp]
    exact ((norm_add_le _ _).trans (add_le_add (h₁ (p x)) (h₀ x))).trans_lt (by linarith)
  refine ⟨hnorm, η * (D * B) + η, ?_, lip_comparison_error hp hg₀ hg₁ he₀ he₁⟩
  simpa only [mul_add, mul_one] using hsmall

end TauCeti

end

end

section

public section

open scoped NNReal

namespace TauCeti

variable {X₀ X₁ V : Type*} [PseudoMetricSpace X₀] [PseudoMetricSpace X₁] [NormedAddCommGroup V]

/-- Uniform and Lipschitz error bounds in a fixed reference metric. -/
structure BoundedPerturbation {X : Type*} [PseudoMetricSpace X] (ε : ℝ≥0) (f g : X → V) : Prop where
  norm_sub_le : ∀ x, ‖g x - f x‖ ≤ ε
  lipschitz_sub : LipschitzWith ε (g - f)

/-- Reversing a bounded perturbation preserves its uniform and Lipschitz bounds. -/
theorem BoundedPerturbation.symm {X : Type*} [PseudoMetricSpace X] {ε : ℝ≥0} {f g : X → V}
    (h : BoundedPerturbation ε f g) : BoundedPerturbation ε g f := by
  refine ⟨fun x => (norm_sub_rev _ _).trans_le (h.norm_sub_le x), ?_⟩
  simpa only [neg_sub] using h.lipschitz_sub.neg

theorem BoundedPerturbation.refl {X : Type*} [PseudoMetricSpace X] (f : X → V) :
    BoundedPerturbation 0 f f := by
  refine ⟨fun x => by simp, ?_⟩
  rw [show f - f = fun _ => 0 from funext fun x => sub_self (f x)]
  exact LipschitzWith.const 0

theorem BoundedPerturbation.trans {X : Type*} [PseudoMetricSpace X]
    {a b : ℝ≥0} {f g h : X → V} (hf : BoundedPerturbation a f g)
    (hg : BoundedPerturbation b g h) : BoundedPerturbation (a + b) f h := by
  have heq : h - f = (g - f) + (h - g) := by abel
  refine ⟨fun x => ?_, heq ▸ (hf.lipschitz_sub.add hg.lipschitz_sub)⟩
  have hx := congrFun heq x
  change h x - f x = (g x - f x) + (h x - g x) at hx
  rw [hx, NNReal.coe_add]
  exact (norm_add_le _ _).trans (add_le_add (hf.norm_sub_le x) (hg.norm_sub_le x))

/-- If each chart can enlarge the covered index set with an arbitrarily small update in both
reference metrics, the entire finite cover can be reached with a prescribed total tolerance.
The state may package varying triangulation types and reference homeomorphisms. -/
theorem exists_finite_cover_perturbation
    {ι State : Type*} [DecidableEq ι] (s : Finset ι) (valid : Finset ι → State → Prop)
    (f : State → X₀ → V) (g : State → X₁ → V)
    {initial : State} (hinit : valid ∅ initial)
    (step : ∀ {t : Finset ι} {i : ι}, i ∉ t → ∀ {p}, valid t p →
      ∀ {a : ℝ≥0}, 0 < a → ∃ q, valid (insert i t) q ∧
        BoundedPerturbation a (f p) (f q) ∧ BoundedPerturbation a (g p) (g q))
    {a : ℝ≥0} (ha : 0 < a) :
    ∃ q, valid s q ∧ BoundedPerturbation a (f initial) (f q) ∧
      BoundedPerturbation a (g initial) (g q) := by
  have aux : ∀ t : Finset ι, ∃ q, valid t q ∧
      BoundedPerturbation (t.card • (a / (s.card + 1))) (f initial) (f q) ∧
      BoundedPerturbation (t.card • (a / (s.card + 1))) (g initial) (g q) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simpa only [Finset.card_empty, zero_nsmul] using
        (show ∃ q, valid ∅ q ∧ BoundedPerturbation 0 (f initial) (f q) ∧
          BoundedPerturbation 0 (g initial) (g q) from
          ⟨initial, hinit, .refl _, .refl _⟩)
    | @insert i t hi ih =>
      obtain ⟨p, hp, hf, hg⟩ := ih
      obtain ⟨q, hq, hf', hg'⟩ :=
        step hi hp (a := a / (s.card + 1)) (div_pos ha (by positivity))
      refine ⟨q, hq, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi, succ_nsmul]
        exact hf.trans hf'
      · rw [Finset.card_insert_of_notMem hi, succ_nsmul]
        exact hg.trans hg'
  obtain ⟨q, hq, hf, hg⟩ := aux s
  have hb : s.card • (a / (s.card + 1)) ≤ a := by
    rw [nsmul_eq_mul, mul_comm]
    calc
      a / ((s.card : ℝ≥0) + 1) * s.card ≤ a / ((s.card : ℝ≥0) + 1) * (s.card + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) zero_le
      _ = a := div_mul_cancel₀ _ (by positivity)
  have hc : ((s.card • (a / (s.card + 1)) : ℝ≥0) : ℝ) ≤ a := by exact_mod_cast hb
  exact ⟨q, hq, ⟨fun x => (hf.norm_sub_le x).trans hc, hf.lipschitz_sub.weaken hb⟩,
    ⟨fun x => (hg.norm_sub_le x).trans hc, hg.lipschitz_sub.weaken hb⟩⟩

end TauCeti

end

end

section

public section

open Set Function _root_.AbstractSimplicialComplex
open scoped NNReal

namespace TauCeti

variable {ι κ α V : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup V]
  {K₀ : _root_.AbstractSimplicialComplex ι} {K : _root_.AbstractSimplicialComplex κ}
  {J : _root_.AbstractSimplicialComplex α}

/-- Compose the error bound and the inverse coordinate bound before applying the
prescribed tolerance in the original coordinates. -/
theorem le_mul_of_coordinate_error {a : ℝ≥0} {b C u v w : ℝ}
    (hscale : (a : ℝ) * C ≤ b) (herror : u ≤ (a : ℝ) * v) (hcoords : v ≤ C * w)
    (hw : 0 ≤ w) : u ≤ b * w := by
  calc
    u ≤ (a : ℝ) * v := herror
    _ ≤ (a : ℝ) * (C * w) := mul_le_mul_of_nonneg_left hcoords a.coe_nonneg
    _ = ((a : ℝ) * C) * w := (mul_assoc _ _ _).symm
    _ ≤ b * w := mul_le_mul_of_nonneg_right hscale hw

/-- A step error measured in the current coordinates has a bound in the original
coordinates by the inverse coordinate bound of the current reference homeomorphism. -/
theorem boundedPerturbation_realization_reference {s : Realization K ≃ₜ Realization K₀}
    {q : Realization J ≃ₜ Realization K} {f : Realization K → V} {g : Realization J → V}
    {a b : ℝ≥0} {C : ℝ} (ha : (a : ℝ) ≤ b) (hscale : (a : ℝ) * C ≤ b)
    (hC : ∀ x y : Realization K,
      ‖(x.val : κ → ℝ) - y.val‖ ≤ C * ‖((s x).val : ι → ℝ) - (s y).val‖)
    (hbound : ∀ x, ‖g x - f (q x)‖ ≤ a)
    (hlip : ∀ x y, ‖(g x - f (q x)) - (g y - f (q y))‖ ≤
      (a : ℝ) * ‖((q x).val : κ → ℝ) - (q y).val‖) :
    let t := (K₀.realizationHomeomorphRange (toFinite K₀.faces)).symm
    BoundedPerturbation b (fun z => f (s.symm (t z))) (fun z => g ((q.trans s).symm (t z))) := by
  dsimp only
  let t := (K₀.realizationHomeomorphRange (toFinite K₀.faces)).symm
  have hpoint (x : _) : q ((q.trans s).symm (t x)) = s.symm (t x) := by
    rw [Homeomorph.symm_trans_apply, q.apply_symm_apply]
  refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · change ‖g ((q.trans s).symm (t x)) - f (s.symm (t x))‖ ≤ _
    simpa only [hpoint] using (hbound ((q.trans s).symm (t x))).trans ha
  · rw [dist_eq_norm, K₀.dist_eq_norm_realizationHomeomorphRange_symm (toFinite K₀.faces)]
    simp only [Pi.sub_apply]
    change ‖(g ((q.trans s).symm (t x)) - f (s.symm (t x))) -
      (g ((q.trans s).symm (t y)) - f (s.symm (t y)))‖ ≤
        (b : ℝ) * ‖((t x).val : ι → ℝ) - (t y).val‖
    have h := hlip ((q.trans s).symm (t x)) ((q.trans s).symm (t y))
    rw [hpoint, hpoint] at h
    have hc := hC (s.symm (t x)) (s.symm (t y))
    rw [s.apply_symm_apply, s.apply_symm_apply] at hc
    exact le_mul_of_coordinate_error hscale h hc (norm_nonneg _)

end TauCeti

end

end

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex
open scoped ContDiff NNReal

namespace TauCeti.AbstractSimplicialComplex

attribute [local instance] Classical.decEq

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : _root_.AbstractSimplicialComplex ι} {f : Realization K → E}

/-- Metric form of the native antilipschitz estimate for an injective star immersion. -/
theorem _root_.TauCeti.IsStarImmersion.exists_pos_norm_coordinates_sub_le
    {n : WithTop ℕ∞} (h : IsStarImmersion n f) (hn : 1 ≤ n) (hi : Injective f) :
    ∃ C > (0 : ℝ), ∀ x y : Realization K,
      ‖(x.val : ι → ℝ) - y.val‖ ≤ C * ‖f x - f y‖ := by
  let e := K.realizationHomeomorphRange (toFinite K.faces)
  obtain ⟨C, hC, hCanti⟩ := h.exists_antilipschitzWith hn hi
  refine ⟨C, NNReal.coe_pos.mpr hC, fun x y => ?_⟩
  have hxy := hCanti.le_mul_dist (e x) (e y)
  rw [dist_eq_norm_realizationHomeomorphRange_symm _ (toFinite K.faces)] at hxy
  simpa only [e, comp_apply, Homeomorph.symm_apply_apply, dist_eq_norm] using hxy

/-- The inverse of a finite geometric refinement is Lipschitz from the original barycentric
coordinates to the refined ones. -/
theorem exists_pos_norm_coordinates_sub_le_of_coordinateSubdivision
    {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJf : J.faces.Finite) :
    letI := (Geometry.SimplicialComplex.finite_vertices hJf).fintype
    ∃ C > (0 : ℝ), ∀ x y : Realization J.vertexScheme,
      ‖(x.val : J.vertices → ℝ) - y.val‖ ≤ C *
        ‖((hJ.coordinateRealizationHomeomorph hJf x).val : ι → ℝ) -
            (hJ.coordinateRealizationHomeomorph hJf y).val‖ := by
  let _ := (Geometry.SimplicialComplex.finite_vertices hJf).fintype
  obtain ⟨C, hC, h⟩ :=
    IsStarImmersion.exists_pos_norm_coordinates_sub_le
      (Geometry.SimplicialComplex.isStarImmersion_realizationToAmbient (K := J) (n := 1))
      le_rfl Geometry.SimplicialComplex.realizationToAmbient_injective
  exact ⟨C, hC, fun x y => by
    rw [hJ.coe_coordinateRealizationHomeomorph_apply, hJ.coe_coordinateRealizationHomeomorph_apply]
    exact h x y⟩

/-- The original coordinates of an edgewise refinement have the same inverse Lipschitz control. -/
theorem exists_pos_norm_coordinates_sub_le_of_edgewiseSubdivision
    [LinearOrder ι] (k : ℕ) :
    letI := Fintype.ofFinite (K.EdgewiseVertex k)
    ∃ C > (0 : ℝ), ∀ x y : Realization (K.edgewiseSubdivision k),
      ‖(x.val : K.EdgewiseVertex k → ℝ) - y.val‖ ≤ C *
        ‖((edgewiseSubdivisionRealizationMap K k x).val : ι → ℝ) -
            (edgewiseSubdivisionRealizationMap K k y).val‖ := by
  let _ := Fintype.ofFinite (K.EdgewiseVertex k)
  let g (x : Realization (K.edgewiseSubdivision k)) : ι → ℝ :=
    (edgewiseSubdivisionRealizationMap K k x).val
  have hi : Injective g :=
    (injective_realization_coe K).comp edgewiseSubdivisionRealizationMap_injective
  have hs : (K.edgewiseSubdivision k).secantMap g = g := by
    funext x
    simp only [secantMap_apply, g]
    change Finsupp.linearCombination ℝ
      (fun u => ((edgewiseSubdivisionRealizationMap K k (vertex _ u)).val : ι → ℝ)) x.val = _
    rw [val_edgewiseSubdivisionRealizationMap_eq_linearExtension, linearExtension_apply]
    exact (Finsupp.apply_linearCombination ℝ Finsupp.lcoeFun _ _).symm
  have h := isStarImmersion_secantMap (n := 1) (hs.symm ▸ hi)
  rw [hs] at h
  exact h.exists_pos_norm_coordinates_sub_le le_rfl hi

end TauCeti.AbstractSimplicialComplex

end

end

end

section

public section

noncomputable section

open Function _root_.AbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

attribute [local instance] Classical.decEq

variable {ι κ ξ : Type*} [Fintype ι] [Fintype κ] [Fintype ξ]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}
  {N : _root_.AbstractSimplicialComplex ξ}

/-- The inverse of a realization homeomorphism has a uniform Lipschitz bound in
barycentric coordinates. -/
@[expose] def HasInverseCoordinateBound (q : Realization K ≃ₜ Realization L) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ x y : Realization K,
    ‖(x.val : ι → ℝ) - y.val‖ ≤ C * ‖((q x).val : κ → ℝ) - (q y).val‖

theorem HasInverseCoordinateBound.refl (K : _root_.AbstractSimplicialComplex ι) :
    HasInverseCoordinateBound (Homeomorph.refl (Realization K)) :=
  ⟨1, le_rfl, fun x y => by simp⟩

theorem HasInverseCoordinateBound.trans {q : Realization K ≃ₜ Realization L}
    {r : Realization L ≃ₜ Realization N} (hq : HasInverseCoordinateBound q)
    (hr : HasInverseCoordinateBound r) : HasInverseCoordinateBound (q.trans r) := by
  obtain ⟨A, hA, hq⟩ := hq
  obtain ⟨B, hB, hr⟩ := hr
  refine ⟨A * B, one_le_mul_of_one_le_of_one_le hA hB, fun x y => ?_⟩
  simp only [Homeomorph.trans_apply, mul_assoc]
  exact (hq x y).trans (mul_le_mul_of_nonneg_left (hr (q x) (q y)) (zero_le_one.trans hA))

theorem hasInverseCoordinateBound_coordinateSubdivision
    {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJf : J.faces.Finite) :
    letI := (Geometry.SimplicialComplex.finite_vertices hJf).fintype
    HasInverseCoordinateBound (hJ.coordinateRealizationHomeomorph hJf) := by
  let := (Geometry.SimplicialComplex.finite_vertices hJf).fintype
  obtain ⟨C, _, hC⟩ := exists_pos_norm_coordinates_sub_le_of_coordinateSubdivision hJ hJf
  exact ⟨max 1 C, le_max_left _ _, fun x y =>
    (hC x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

theorem hasInverseCoordinateBound_edgewiseSubdivision [LinearOrder ι] {k : ℕ} (hk : k ≠ 0) :
    letI := Fintype.ofFinite (K.EdgewiseVertex k)
    HasInverseCoordinateBound (edgewiseSubdivisionRealizationHomeomorph K hk) := by
  let := Fintype.ofFinite (K.EdgewiseVertex k)
  obtain ⟨C, _, hC⟩ := exists_pos_norm_coordinates_sub_le_of_edgewiseSubdivision (K := K) k
  refine ⟨max 1 C, le_max_left _ _, fun x y => ?_⟩
  simp only [edgewiseSubdivisionRealizationHomeomorph_apply]
  exact (hC x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end TauCeti.AbstractSimplicialComplex

end

end

end
