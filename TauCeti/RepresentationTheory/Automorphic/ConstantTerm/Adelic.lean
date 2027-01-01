/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.UnipotentRadical
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
import TauCeti.Algebra.AlgebraicGroup.Parabolic.UnipotentRadical
import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Transitivity

/-!
# Constant terms along closed subgroups of an adelic group

Let `G` be an affine group of finite type over a number field `K`, let `P` be a closed subgroup of
`G`, for instance a parabolic subgroup, and let `N` be its unipotent radical. The *constant term*
along `P` of a left `G(K)`-invariant function `f` on `G(𝔸_K)` is

  `f_P(g) = ∫_{N(K) \ N(𝔸_K)} f(n g) dn`

for the invariant measure of total mass one. This is `Subgroup.constantTerm` for the diagonal
`Γ = G(K)` and the adelic points of `N`.

The quotient `N(K) \ N(𝔸_K)` is compact, because `N` is unipotent and `K` is a number field
(`TauCeti.AdelicPoints.compactSpace_unipotentRadicalPoints_quotient`).

If `P ⊆ Q` are parabolic subgroups, then `f_P = (f_Q)_P` for continuous `f`. So for a reductive
group `G`, the constant terms of `f` along all proper parabolic subgroups vanish as soon as those
along the maximal ones (`TauCeti.HopfIdeal.IsMaximalParabolic`) do. This is the condition for an
automorphic form to be a cusp form. In terms of defining Hopf ideals, `P ⊆ Q` is `Q ≤ P`, and the
whole group is `⊥`.

## Main declarations

* `TauCeti.AdelicPoints.constantTerm`: the constant term along `P`.
* `TauCeti.AdelicPoints.constantTerm_zero`, `TauCeti.AdelicPoints.constantTerm_smul` and
  `TauCeti.AdelicPoints.constantTerm_add`: it is linear on continuous functions left invariant under
  the rational points of `N`.
* `TauCeti.AdelicPoints.constantTerm_comp_mul_right`: it commutes with right translation.
* `TauCeti.AdelicPoints.constantTerm_bot`: `f_G = f` if the unipotent radical of `G` is trivial.
* `TauCeti.AdelicPoints.constantTerm_conjugate`: `f_{γPγ⁻¹}(γ g) = f_P(g)` for `γ ∈ G(K)`.
* `TauCeti.AdelicPoints.constantTerm_conjugate_eq_zero_iff`: `f_{γPγ⁻¹} = 0` exactly when `f_P = 0`.
* `TauCeti.AdelicPoints.constantTerm_diagonal_mul`: `f_P` is left invariant under `P(K)`.
* `TauCeti.AdelicPoints.constantTerm_mul_left_of_mem_unipotentRadicalPoints`: `f_P` is left
  invariant under `N(𝔸_K)`.
* `TauCeti.AdelicPoints.constantTerm_constantTerm_of_isParabolic`: `(f_Q)_P = f_P` for parabolic
  subgroups `P ⊆ Q`. In particular `f_Q = 0` implies `f_P = 0`
  (`TauCeti.AdelicPoints.constantTerm_eq_zero_of_isParabolic`). Both hold for closed subgroups
  `R_u(Q) ⊆ P ⊆ Q` (`TauCeti.AdelicPoints.constantTerm_constantTerm_of_le`,
  `TauCeti.AdelicPoints.constantTerm_eq_zero_of_le`).
* `TauCeti.AdelicPoints.constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite`: the constant
  term computed in the coordinates `∏_w G(K_w) × G(𝔸_{K,f})`. It vanishes there exactly when it
  vanishes on `G(𝔸_K)`
  (`TauCeti.AdelicPoints.constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite_eq_zero_iff`).
* `TauCeti.AdelicPoints.forall_isParabolic_constantTerm_eq_zero_iff`: the constant terms along all
  proper parabolic subgroups vanish exactly when those along the maximal ones do.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definition 6.13.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat
open scoped MeasureTheory

universe u

namespace TauCeti

namespace AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **constant term** `f_P(g) = ∫ f(n g) dn` along a closed subgroup `P` of `G`, over the
compact quotient `N(K) \ N(𝔸_K)` for the unipotent radical `N` of `P`. It has this meaning when `f`
is continuous and left invariant under `G(K)`. -/
def constantTerm (P : HopfIdeal K G) (f : AdelicPoints (𝓞 K) K G → V) :
    AdelicPoints (𝓞 K) K G → V :=
  (diagonal (𝓞 K) K G).range.constantTerm (unipotentRadicalPoints P) f

/-- The constant term along `P` as a constant term for the rational diagonal. -/
theorem constantTerm_def (P : HopfIdeal K G) (f : AdelicPoints (𝓞 K) K G → V) :
    constantTerm P f = (diagonal (𝓞 K) K G).range.constantTerm (unipotentRadicalPoints P) f :=
  (rfl)

/-- The constant term of the zero function is zero. -/
@[simp]
theorem constantTerm_zero (P : HopfIdeal K G) :
    constantTerm P (0 : AdelicPoints (𝓞 K) K G → V) = 0 :=
  Subgroup.constantTerm_zero _ _

/-- The constant term commutes with multiplication by scalars. -/
@[simp]
theorem constantTerm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
    (P : HopfIdeal K G) (c : 𝕜) (f : AdelicPoints (𝓞 K) K G → V) :
    constantTerm P (c • f) = c • constantTerm P f :=
  Subgroup.constantTerm_smul _ _ c f

/-- The constant term commutes with right translation. -/
theorem constantTerm_comp_mul_right (P : HopfIdeal K G) (f : AdelicPoints (𝓞 K) K G → V)
    (y : AdelicPoints (𝓞 K) K G) :
    constantTerm P (fun x ↦ f (x * y)) = fun x ↦ constantTerm P f (x * y) := by
  simp only [constantTerm_def, Subgroup.constantTerm_comp_mul_right]

variable {f : AdelicPoints (𝓞 K) K G → V}

/-- **The constant term along the whole group**: `f_G = f` if the unipotent radical of `G` is
trivial, for instance if `G` is reductive. The whole group is cut out by the zero ideal. -/
theorem constantTerm_bot [CompleteSpace V]
    (hG : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation K G)
    (f : AdelicPoints (𝓞 K) K G → V) : constantTerm ⊥ f = f := by
  refine Subgroup.constantTerm_eq_self fun n hn x ↦ ?_
  rw [unipotentRadicalPoints_bot hG, Subgroup.mem_bot] at hn
  rw [hn, one_mul]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A function left invariant under the rational points of the unipotent radical of `P` is left
invariant under the rational points of `G` in its adelic points. -/
private theorem apply_mul_of_mem_range_diagonal_inf {P : HopfIdeal K G}
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x) :
    ∀ γ ∈ (diagonal (𝓞 K) K G).range ⊓ unipotentRadicalPoints P, ∀ x, f (γ * x) = f x := by
  rintro _ ⟨⟨γ, rfl⟩, hγ⟩ x
  exact hinv γ ((diagonal_mem_unipotentRadicalPoints_iff P γ).mp hγ) x

/-- The constant term along `P` is additive on continuous functions which are left invariant under
the rational points of the unipotent radical of `P`. -/
theorem constantTerm_add (P : HopfIdeal K G) {f' : AdelicPoints (𝓞 K) K G → V}
    (hf : Continuous f)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    (hf' : Continuous f')
    (hinv' : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f' (diagonal (𝓞 K) K G γ * x) = f' x) :
    constantTerm P (f + f') = constantTerm P f + constantTerm P f' :=
  Subgroup.constantTerm_add _ _ hf (apply_mul_of_mem_range_diagonal_inf hinv) hf'
    (apply_mul_of_mem_range_diagonal_inf hinv')

/-- Constant terms along conjugate subgroups: `f_{γPγ⁻¹}(γ g) = f_P(g)` for `γ ∈ G(K)`. Of the
invariance of `f` under `G(K)` this uses `γ` and the rational points of the unipotent radical of
`γ P γ⁻¹`. -/
theorem constantTerm_conjugate (P : HopfIdeal K G)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    (γ : WithConv (G →ₐ[K] K)) (hγf : ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    (hinv : ∀ δ ∈ quotientPointsSubgroup G.obj (P.conjugate γ).unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G δ * x) = f x)
    (g : AdelicPoints (𝓞 K) K G) :
    constantTerm (P.conjugate γ) f (diagonal (𝓞 K) K G γ * g) = constantTerm P f g :=
  Subgroup.constantTerm_mul_left_of_map_conj_eq _ _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
    (map_conj_unipotentRadicalPoints P γ) hf hγf
    (apply_mul_of_mem_range_diagonal_inf hinv) g

/-- The constant terms along `P` and along its conjugate by `γ ∈ G(K)` vanish together, if `f` is
left invariant under `γ` and under the rational points of the unipotent radical of `γ P γ⁻¹`. -/
theorem constantTerm_conjugate_eq_zero_iff (P : HopfIdeal K G)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    (γ : WithConv (G →ₐ[K] K)) (hγf : ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    (hinv : ∀ δ ∈ quotientPointsSubgroup G.obj (P.conjugate γ).unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G δ * x) = f x) :
    constantTerm (P.conjugate γ) f = 0 ↔ constantTerm P f = 0 := by
  rw [funext_iff, (Group.mulLeft_bijective (diagonal (𝓞 K) K G γ)).surjective.forall, funext_iff]
  simp only [constantTerm_conjugate P hf γ hγf hinv, Pi.zero_apply]

/-- The constant term along `P` is left invariant under each `p ∈ P(K)` under which `f` is, if `f`
is left invariant under `N(K)`. In particular it is left invariant under `P(K)` if `f` is. -/
theorem constantTerm_diagonal_mul (P : HopfIdeal K G)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    {p : WithConv (G →ₐ[K] K)} (hp : p ∈ quotientPointsSubgroup G.obj P (CommAlgCat.of K K))
    (hpf : ∀ x, f (diagonal (𝓞 K) K G p * x) = f x)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    (g : AdelicPoints (𝓞 K) K G) :
    constantTerm P f (diagonal (𝓞 K) K G p * g) = constantTerm P f g := by
  have hP := HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup P hp
  simpa only [hP] using constantTerm_conjugate P hf p hpf (by simpa only [hP] using hinv) g

/-- The constant term along `P` is left invariant under the adelic points `N(𝔸_K)` of the unipotent
radical of `P`. This only uses that `f` is left invariant under `N(K)`. -/
theorem constantTerm_mul_left_of_mem_unipotentRadicalPoints (P : HopfIdeal K G)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    {n : AdelicPoints (𝓞 K) K G} (hn : n ∈ unipotentRadicalPoints P) (g : AdelicPoints (𝓞 K) K G) :
    constantTerm P f (n * g) = constantTerm P f g :=
  Subgroup.constantTerm_mul_left _ _ hn hf (apply_mul_of_mem_range_diagonal_inf hinv) g

/-! ### Constant terms along nested parabolic subgroups -/

/-- **Transitivity of constant terms**: `(f_Q)_P = f_P` for closed subgroups `R_u(Q) ⊆ P ⊆ Q` of
`G`, if `f` is continuous and left invariant under the rational points of the unipotent radical of
`P`. The inclusions are reversed on defining ideals. For parabolic subgroups `P ⊆ Q` the first
inclusion is automatic, see `TauCeti.AdelicPoints.constantTerm_constantTerm_of_isParabolic`. -/
theorem constantTerm_constantTerm_of_le {P Q : HopfIdeal K G} (hQP : Q ≤ P)
    (hPQ : P ≤ Q.unipotentRadical) (hf : Continuous f)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x) :
    constantTerm P (constantTerm Q f) = constantTerm P f :=
  Subgroup.constantTerm_constantTerm_of_le _ (unipotentRadicalPoints_le_of_le hQP hPQ)
    (range_diagonal_inf_unipotentRadicalPoints_le_normalizer hQP) hf
    (apply_mul_of_mem_range_diagonal_inf hinv)

/-- **Transitivity of constant terms for parabolic subgroups**: `(f_Q)_P = f_P` if `P ⊆ Q` and `P`
is parabolic, for continuous `f` left invariant under the rational points of the unipotent radical
of `P`. The inclusion is reversed on defining ideals. -/
theorem constantTerm_constantTerm_of_isParabolic {P Q : HopfIdeal K G}
    (hP : HopfIdeal.IsParabolic K G.obj P) (hQP : Q ≤ P) (hf : Continuous f)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x) :
    constantTerm P (constantTerm Q f) = constantTerm P f :=
  constantTerm_constantTerm_of_le hQP (hP.le_unipotentRadical_of_le hQP) hf hinv

/-- If `R_u(Q) ⊆ P ⊆ Q` and the constant term of `f` along `Q` vanishes, so does the constant term
along `P`, for Borel measurable `f` left invariant under the rational points of the unipotent
radical of `P`. The inclusions are reversed on defining ideals. For parabolic subgroups `P ⊆ Q` the
first inclusion is automatic, see `TauCeti.AdelicPoints.constantTerm_eq_zero_of_isParabolic`. -/
theorem constantTerm_eq_zero_of_le {P Q : HopfIdeal K G} (hQP : Q ≤ P)
    (hPQ : P ≤ Q.unipotentRadical)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    (h : constantTerm Q f = 0) : constantTerm P f = 0 :=
  Subgroup.constantTerm_eq_zero_of_le _ (unipotentRadicalPoints_le_of_le hQP hPQ)
    (range_diagonal_inf_unipotentRadicalPoints_le_normalizer hQP) hf
    (apply_mul_of_mem_range_diagonal_inf hinv) h

/-- If `P ⊆ Q`, `P` is parabolic and the constant term of `f` along `Q` vanishes, so does the
constant term along `P`, for Borel measurable `f` left invariant under the rational points of the
unipotent radical of `P`. The inclusion is reversed on defining ideals. -/
theorem constantTerm_eq_zero_of_isParabolic {P Q : HopfIdeal K G}
    (hP : HopfIdeal.IsParabolic K G.obj P) (hQP : Q ≤ P)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    (hinv : ∀ γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K),
      ∀ x, f (diagonal (𝓞 K) K G γ * x) = f x)
    (h : constantTerm Q f = 0) : constantTerm P f = 0 :=
  constantTerm_eq_zero_of_le hQP (hP.le_unipotentRadical_of_le hQP) hf hinv h

/-- **The constant term in coordinates.** For a function `f` on `∏_w G(K_w) × G(𝔸_{K,f})` which is
left invariant under the rational points of the unipotent radical `N` of `P`, the constant term
along the adelic points of `N` is the constant term along `P` of `f` as a function on `G(𝔸_K)`. -/
theorem constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite (P : HopfIdeal K G)
    {f : (∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G → V}
    (hf : Measurable[borel _, borel V] f)
    (hinv : ∀ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G ⊓
      unipotentRadicalPointsOfInfinitePlacesFinite P, ∀ x, f (γ * x) = f x)
    (x : AdelicPoints (𝓞 K) K G) :
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G).constantTerm
        (unipotentRadicalPointsOfInfinitePlacesFinite P) f
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G x) =
      constantTerm P (fun y ↦ f (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G y)) x :=
  Subgroup.constantTerm_map_continuousMulEquiv _ _
    (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G)
    (rationalSubgroupOfInfinitePlacesFinite_def _ _ _).symm
    (unipotentRadicalPointsOfInfinitePlacesFinite_def P).symm hf hinv x

/-- The constant term along `P` vanishes in the coordinates `∏_w G(K_w) × G(𝔸_{K,f})` exactly when
it vanishes on `G(𝔸_K)`. -/
theorem constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite_eq_zero_iff (P : HopfIdeal K G)
    {f : (∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G → V}
    (hf : Measurable[borel _, borel V] f)
    (hinv : ∀ γ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G ⊓
      unipotentRadicalPointsOfInfinitePlacesFinite P, ∀ x, f (γ * x) = f x) :
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G).constantTerm
        (unipotentRadicalPointsOfInfinitePlacesFinite P) f = 0 ↔
      constantTerm P (fun x ↦ f (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G x)) = 0 := by
  rw [funext_iff,
    (EquivLike.surjective (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G)).forall, funext_iff]
  simp only [constantTerm_unipotentRadicalPointsOfInfinitePlacesFinite P hf hinv, Pi.zero_apply]

/-- **Cuspidality can be tested on maximal parabolic subgroups.** Let `G` be reductive and `f` a
Borel measurable left `G(K)`-invariant function. The constant terms of `f` along all proper
parabolic subgroups vanish exactly when those along the maximal parabolic subgroups do. -/
theorem forall_isParabolic_constantTerm_eq_zero_iff (hG : reductiveCommHopfAlgProperty K G)
    (hf : Measurable[borel (AdelicPoints (𝓞 K) K G), borel V] f)
    (hinv : ∀ γ x, f (diagonal (𝓞 K) K G γ * x) = f x) :
    (∀ P : HopfIdeal K G, HopfIdeal.IsParabolic K G.obj P → P ≠ ⊥ → constantTerm P f = 0) ↔
      ∀ P : HopfIdeal K G, HopfIdeal.IsMaximalParabolic K G.obj P → constantTerm P f = 0 := by
  refine ⟨fun h P hP ↦ h P hP.isParabolic hP.ne_bot, fun h P hP hP' ↦ ?_⟩
  have := hG.smooth
  obtain ⟨Q, hQP, hQ⟩ := hP.exists_isMaximalParabolic_le hP' hG.geometricallyConnected
  exact constantTerm_eq_zero_of_isParabolic hP hQP hf (fun γ _ ↦ hinv γ) (h Q hQ)

end AdelicPoints

end TauCeti
