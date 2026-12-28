/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Orientation.Basic
public import TauCeti.Geometry.Manifold.Degree.OrientationTrue
public import TauCeti.Geometry.Manifold.Morse.Boundary.UnstableOrientation
public import TauCeti.Geometry.Manifold.Morse.DG.Cochain.Augmentation
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.TransportSign
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Maxima
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid
import TauCeti.Geometry.Manifold.Orientation.Cover.Character
import TauCeti.Geometry.Manifold.RegularValue.Fibre

/-!
# Counting configurations into a maximum with the holonomy of the orientation local system

Let `φ : M → M'` be a continuous map between closed manifolds of the same dimension `n`, not assumed
orientable, with an orientation-true lift `Φ` (`TauCeti.Manifold.OrientationTrueLift`). Let `f₀` and
`f₁` be Morse functions on `M` and `M'` with Morse–Smale adapted pseudo-gradients `X₀` and `X₁` for
which `φ` is Morse–Smale, and let `𝔬₀` and `𝔬₁` orient the unstable manifolds. Loops in `M'` are
taken at the base point `y₀` of a map `θ : M' → M'`, homotopic to the identity through `K`, which
sends the critical points of `f₁`, and the images of those of `f₀`, to `y₀`.

A configuration into a critical point `r` of index `n` of `f₁` leaves a critical point `p` of index
`n` of `f₀` and ends at a point `x` of `W^u(p)` with `φ x = r`. Its loop is the image under `θ ∘ φ`
of a path from `p` to `x` inside the open cell `W^u(p)`, along which the unstable orientation is
transported to itself. So the holonomy of the orientation local system `o_{M'}` along this loop
compares `Φ` at `x` with the unstable orientations of `p` and `r`, up to signs which depend only on
`p` and on `r` (`orientation_ρ_morseContinuationEvaluation`). These signs are

* the **twisted fundamental sign** `ε₁(r)` (`twistedFundamentalSign`), which compares the unstable
  orientation of `r` with a fixed orientation `o₁` of `T_{y₀} M'`, along the trace of `r` under `K`;
* the **pulled back fundamental sign** `ε₀(p)` (`pullbackFundamentalSign`), which compares in the
  same way the image under `Φ` of the unstable orientation of `p`, at the point `φ p`, and includes
  the holonomy along the track of `p` under the homotopy `H` from `g ∘ θ₀` to `θ ∘ φ`.

Suppose that the continuation chain system `T` along `φ` gives every configuration as above the sign
of `d_x φ` for the unstable orientations of `W^u(p)` and `W^u(r)` (`unstableCellSign`). The product
of this sign with the comparison of `Φ` and the unstable orientations is the local sign of `Φ` at
`x`, in which the unstable orientations no longer appear. Hence the count of configurations with
holonomy is `n(p, r) = ε₀(p) ε₁(r) ∑ₓ sign_Φ(x)` over the points `x` of `W^u(p) ∩ φ⁻¹{r}`
(`morseHolonomyCount_orientation_eq`), and when `M'` is connected
`∑ₚ n(p, r) ε₀(p) = deg(Φ) ε₁(r)`, for the degree of the orientation-true lift `Φ`
(`sum_morseHolonomyCount_orientation_mul_eq_degree`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedFundamentalSign`: the sign of a maximum of `f₁` for a fixed orientation at the base point.
* `pullbackFundamentalSign`: the sign of a maximum of `f₀`, read in `M'` through `Φ`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedFundamentalSign_orientationAt`, `pullbackFundamentalSign_orientationAt`: over oriented
  manifolds both signs are fundamental signs.
* `orientation_ρ_morseContinuationEvaluation`: the holonomy of the orientation local system along a
  configuration into a maximum.
* `IsMorseSmaleMap.morseHolonomyCount_orientation_eq`: the count with holonomy as a sum of
  local signs of `Φ`.
* `IsMorseSmaleMap.sum_morseHolonomyCount_orientation_mul_eq_degree`: the sum over the critical
  points of `f₀` is the degree of `Φ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953 (the twist by the orientation local system
  for nonorientable manifolds).
* P. Olum, *Mappings of manifolds and the notion of degree*, Annals of Mathematics 58 (1953),
  458-480 (orientation-true maps and their degree).
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

/-! ### The signs of the maxima -/

section TwistedSign

variable [CompactSpace M'] (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (𝔬₁ : MorseOrientation f₁ X₁)
  {θ : C(M', M')} (K : (ContinuousMap.id M').Homotopy θ) {y₀ : M'}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (o₁ : Orientation ℝ (TangentSpace 𝓘(ℝ, E') y₀) (Fin (finrank ℝ E')))

/-- The **twisted fundamental sign** of a critical point `r` of top index, for an orientation `o₁`
of `T_{y₀} M'`: it is `1` if transport along the trace of `r` under `K`, a path from `r` to `y₀`,
carries the unstable orientation of `r` to `o₁`, and `-1` if it carries it to the opposite
orientation. If `M'` is oriented and `o₁` is its orientation at `y₀`, this is the fundamental sign
of `r` (`twistedFundamentalSign_orientationAt`); in general it orients the maxima relative to the
orientation local system of `M'`. -/
def twistedFundamentalSign {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E') : ℤˣ :=
  VectorBundleOrientationCover.traceSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
    (Fintype.card_fin _) K (hθ r) (hX₁.unstableOrientation 𝔬₁ hr) o₁

/-- The defining formula of the twisted fundamental sign. -/
theorem twistedFundamentalSign_def {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E') :
    hX₁.twistedFundamentalSign 𝔬₁ K hθ o₁ hr =
      VectorBundleOrientationCover.traceSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
        (Fintype.card_fin _) K (hθ r) (hX₁.unstableOrientation 𝔬₁ hr) o₁ :=
  (rfl)

omit [CompactSpace M'] [T2Space M'] in
/-- Over an oriented manifold the trace sign of an orientation `o` of a tangent space, for the
orientation of the manifold at the base point, compares `o` with the orientation of the manifold. -/
private theorem traceSign_orientationAt
    (oM' : Manifold.Orientation 𝓘(ℝ, E') M' (Fin (finrank ℝ E')))
    {x : M'} (hx : θ x = y₀) (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E') x) (Fin (finrank ℝ E')))
    [Decidable (o = oM'.orientationAt x)] :
    (VectorBundleOrientationCover.traceSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
      (Fintype.card_fin _) K hx o (oM'.orientationAt y₀) : ℤ) =
        if o = oM'.orientationAt x then 1 else -1 := by
  have h := oM'.toVectorBundleOrientation.transportSign_eq_one (Fintype.card_fin _)
    ((K.evalAt x).cast (ContinuousMap.id_apply x).symm hx.symm)
  simp only [Manifold.Orientation.toVectorBundleOrientation_apply] at h
  have key (o o' : Orientation ℝ E' (Fin (finrank ℝ E'))) : o = o' ∨ o = -o' :=
    o.eq_or_eq_neg o' (Nat.card_fin _)
  rw [VectorBundleOrientationCover.traceSign_def]
  split_ifs with ho
  · rw [ho, h, Units.val_one]
  · have ho' : o = -(oM'.orientationAt x) := (key o (oM'.orientationAt x)).resolve_left ho
    rw [ho', VectorBundleOrientationCover.transportSign_neg_left, h, Units.val_neg, Units.val_one]

/-- **Over an oriented manifold the twisted fundamental sign is the fundamental sign**, when the
orientation at the base point is that of the manifold. -/
theorem twistedFundamentalSign_orientationAt
    (oM' : Manifold.Orientation 𝓘(ℝ, E') M' (Fin (finrank ℝ E')))
    {r : criticalPoints 𝓘(ℝ, E') f₁} (hr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E') :
    (hX₁.twistedFundamentalSign 𝔬₁ K hθ (oM'.orientationAt y₀) hr : ℤ) =
      hX₁.fundamentalSign 𝔬₁ oM' r := by
  classical
  rw [twistedFundamentalSign_def, traceSign_orientationAt, fundamentalSign_of_morseIndex_eq hr]

end TwistedSign

section PullbackSign

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) {φ : C(M, M')}
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀) {θ : C(M', M')} {y₀ : M'}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (g : C(Y₀, M')) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {d : ℕ} (hd : finrank ℝ E' = d) (Φ : Manifold.OrientationTrueLift 𝓘(ℝ, E) 𝓘(ℝ, E') φ)
  (K : (ContinuousMap.id M').Homotopy θ) (𝔬₀ : MorseOrientation f₀ X₀)
  (o₁ : Orientation ℝ (TangentSpace 𝓘(ℝ, E') y₀) (Fin (finrank ℝ E'))) (R : Type) [CommRing R]

/-- The **pulled back fundamental sign** of a critical point `p` of top index of `f₀`, for an
orientation-true lift `Φ` of `φ : M → M'` and an orientation `o₁` of `T_{y₀} M'`, as a unit of `R`:
the sign which compares with `o₁` the orientation of `T_{φ p} M'` that `Φ` assigns to the unstable
orientation of `p`, transported along the trace of `φ p` under `K`, divided by the holonomy of the
orientation local system of `M'` along the track of `p` under the homotopy `H` from `g ∘ θ₀` to
`θ ∘ φ`. -/
def pullbackFundamentalSign {p : criticalPoints 𝓘(ℝ, E) f₀}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E) : Rˣ :=
  ((RankOneLocalSystem.orientation R hd y₀).ρ
      (H.mooreTrackLoop (comp_apply_criticalPoints_eq hθ₀ g hg p) (hθφ p)))⁻¹ *
    Units.map (Int.castRingHom R).toMonoidHom
      (VectorBundleOrientationCover.traceSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
        (Fintype.card_fin _) K (hθφ p) (Φ.mapOrientation p (hX₀.unstableOrientation 𝔬₀ hp)) o₁)

/-- The defining formula of the pulled back fundamental sign. -/
theorem pullbackFundamentalSign_def {p : criticalPoints 𝓘(ℝ, E) f₀}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E) :
    hX₀.pullbackFundamentalSign hθ₀ hθφ g hg H hd Φ K 𝔬₀ o₁ R hp =
      ((RankOneLocalSystem.orientation R hd y₀).ρ
          (H.mooreTrackLoop (comp_apply_criticalPoints_eq hθ₀ g hg p) (hθφ p)))⁻¹ *
        Units.map (Int.castRingHom R).toMonoidHom
          (VectorBundleOrientationCover.traceSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
            (Fintype.card_fin _) K (hθφ p)
            (Φ.mapOrientation p (hX₀.unstableOrientation 𝔬₀ hp)) o₁) :=
  (rfl)

/-- The pulled back fundamental sign is a sign: its square is `1`. -/
@[simp]
theorem pullbackFundamentalSign_mul_self {p : criticalPoints 𝓘(ℝ, E) f₀}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E) :
    hX₀.pullbackFundamentalSign hθ₀ hθφ g hg H hd Φ K 𝔬₀ o₁ R hp *
      hX₀.pullbackFundamentalSign hθ₀ hθφ g hg H hd Φ K 𝔬₀ o₁ R hp = 1 := by
  rw [pullbackFundamentalSign_def, RankOneLocalSystem.orientation_ρ_apply, ← map_inv, ← map_mul,
    ← map_mul, Int.units_mul_self, map_one]

/-- **Between oriented manifolds the pulled back fundamental sign is the fundamental sign**, when
`Φ` carries the orientation of `M` at `p` to that of `M'` and the orientation at the base point is
that of `M'`. -/
theorem pullbackFundamentalSign_orientationAt
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (oM' : Manifold.Orientation 𝓘(ℝ, E') M' (Fin (finrank ℝ E')))
    {p : criticalPoints 𝓘(ℝ, E) f₀} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E)
    (hΦ : Φ.mapOrientation p (oM.orientationAt p) = oM'.orientationAt (φ p)) :
    (hX₀.pullbackFundamentalSign hθ₀ hθφ g hg H hd Φ K 𝔬₀ (oM'.orientationAt y₀) R hp : R) =
      (hX₀.fundamentalSign 𝔬₀ oM p : ℤ) := by
  classical
  rw [pullbackFundamentalSign_def, RankOneLocalSystem.orientation_ρ_apply,
    Manifold.OrientationCover.orientationCharacter_eq_orientationCharacter_tangentSpace
      (E := E') (M := M') hd y₀,
    oM'.toVectorBundleOrientation.orientationCharacter_eq_one (Fintype.card_fin _),
    map_one, inv_one, one_mul]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Int.coe_castRingHom]
  rw [traceSign_orientationAt K oM', fundamentalSign_of_morseIndex_eq hp, ← hΦ]
  exact congrArg _ (if_congr (Φ.mapOrientation_injective p).eq_iff rfl rfl)

end PullbackSign

/-! ### The holonomy along a configuration into a maximum -/

section Holonomy

omit [FiniteDimensional ℝ E'] [T2Space M'] in
/-- Recasting the endpoint of a path along `b₁ = b` does not change its transport sign, for a
family of orientations of the tangent spaces at the points of a set. -/
private theorem transportSign_cast {S : Set M'}
    (o : ∀ b ∈ S, Orientation ℝ (TangentSpace 𝓘(ℝ, E') b) (Fin (finrank ℝ E'))) {b₀ b₁ b : M'}
    (γ : Path b₀ b₁) (h : b₁ = b) (hb₁ : b₁ ∈ S) (hb : b ∈ S)
    (o₀ : Orientation ℝ (TangentSpace 𝓘(ℝ, E') b₀) (Fin (finrank ℝ E'))) :
    VectorBundleOrientationCover.transportSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
        (Fintype.card_fin _) (γ.cast rfl h.symm) o₀ (o b hb) =
      VectorBundleOrientationCover.transportSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
        (Fintype.card_fin _) γ o₀ (o b₁ hb₁) := by
  subst h
  rfl

omit [CompactSpace M] [T2Space M] [T2Space M'] in
/-- **The local sign of an orientation-true lift through arbitrary orientations.** For orientations
`o` of `T_x M` and `o'` of `T_{φ x} M'`, the sign of the derivative of `φ` at `x` for `o` and `o'`
times the sign comparing `Φ o` with `o'` is the local sign of `Φ` at `x`. -/
private theorem transportSign_refl_mul_linearMapSign {φ : C(M, M')}
    (Φ : Manifold.OrientationTrueLift 𝓘(ℝ, E) 𝓘(ℝ, E') φ) (hdim : finrank ℝ E = finrank ℝ E')
    {x : M}
    (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (finrank ℝ E)))
    (o' : Orientation ℝ (TangentSpace 𝓘(ℝ, E') (φ x)) (Fin (finrank ℝ E'))) :
    (VectorBundleOrientationCover.transportSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
        (Fintype.card_fin _) (Path.refl (φ x)) (Φ.mapOrientation x o) o' : ℤ) *
      Orientation.linearMapSign (o.reindex ℝ _ (finCongr hdim)) o'
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ x).toLinearMap = Φ.sign hdim x := by
  rw [Φ.sign_eq_linearMapSign hdim o]
  generalize hs : VectorBundleOrientationCover.transportSign
    (TangentSpace 𝓘(ℝ, E') : M' → Type _) (Fintype.card_fin _) (Path.refl (φ x))
    (Φ.mapOrientation x o) o' = s
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [VectorBundleOrientationCover.transportSign_eq_one_iff,
      VectorBundleOrientationCover.orientationTransport_refl, Equiv.refl_apply] at hs
    rw [hs, Units.val_one, one_mul]
  · rw [VectorBundleOrientationCover.transportSign_eq_neg_one_iff,
      VectorBundleOrientationCover.orientationTransport_refl, Equiv.refl_apply] at hs
    rw [hs, Units.val_neg, Units.val_one, neg_one_mul]
    exact (Orientation.linearMapSign_neg_right (W := TangentSpace 𝓘(ℝ, E') (φ x))
      (Fintype.card_fin _)).symm

variable [CompactSpace M'] {ι : Type*} [Countable ι] {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {φ : C(M, M')} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) {hf₀ : IsMorse 𝓘(ℝ, E) f₀}
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {θ : C(M', M')} {y₀ : M'} (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  {R : Type} [CommRing R] {d : ℕ} (hd : finrank ℝ E' = d)
  (Φ : Manifold.OrientationTrueLift 𝓘(ℝ, E) 𝓘(ℝ, E') φ)
  (K : (ContinuousMap.id M').Homotopy θ) (𝔬₀ : MorseOrientation f₀ X₀)
  (𝔬₁ : MorseOrientation f₁ X₁)
  (o₁ : Orientation ℝ (TangentSpace 𝓘(ℝ, E') y₀) (Fin (finrank ℝ E')))

/-- **The holonomy of the orientation local system along a configuration into a maximum.** Let `u`
be a configuration along `φ` from `p` to `r`, critical points of top index, which ends at a point
`x` of `W^u(p)` with `φ x = r`. The holonomy of the orientation local system of `M'` along the loop
of `u` is the product of three signs: the sign of `Φ` applied to the unstable orientation of `p`
along the trace of `φ p`, the sign comparing at `φ x` the image under `Φ` of the unstable
orientation of `p` with the unstable orientation of `r`, and the twisted fundamental sign of `r`. -/
theorem orientation_ρ_morseContinuationEvaluation {p : criticalPoints 𝓘(ℝ, E) f₀}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E) {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E')
    (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)
    (hx : u.val.1.val.1 ∈ hX₀.flow.unstableSet p) (hu : φ u.val.1.val.1 = r)
    (hφx : φ u.val.1.val.1 ∈ hX₁.flow.unstableSet r) :
    (RankOneLocalSystem.orientation R hd y₀).ρ (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁
        hc₀ hc₁ hdense₀ hdense₁ hθφ hθ p r u) =
      Units.map (Int.castRingHom R).toMonoidHom
        (VectorBundleOrientationCover.traceSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
            (Fintype.card_fin _) K (hθφ p)
            (Φ.mapOrientation p (hX₀.unstableOrientation 𝔬₀ hp)) o₁ *
          VectorBundleOrientationCover.transportSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
            (Fintype.card_fin _) (Path.refl (φ u.val.1.val.1))
            (Φ.mapOrientation _ (unstableOrientationAt 𝔬₀ hf₀ hp hx))
            (unstableOrientationAt 𝔬₁ hf₁ hr hφx) *
          hX₁.twistedFundamentalSign 𝔬₁ K hθ o₁ hr) := by
  -- The half-trajectory of `X₀` from `p` to its end, which stays in `W^u(p)`, and its image, a path
  -- from `φ p` to `r`. The loop of the configuration is the image of the latter under `θ`.
  let δ : Path (p : M) u.val.1.val.1 :=
    (hX₀.morseLatourPath h₀ hf₀ hc₀ (hdense₀ p) u.val.1).toPath.cast
      (source_morseLatourPath ..).symm (target_morseLatourPath ..).symm
  have hδ (t) : δ t ∈ hX₀.flow.unstableSet p := by
    rw [Path.cast_coe, MoorePath.toPath_apply, morseLatourPath_apply]
    exact morseLatourLevelPoint_mem_unstableSet hf₀ hc₀ (hdense₀ p) u.val.1.property hx _
  let γ : Path (φ p) (r : M') := (δ.map φ.continuous).cast rfl hu.symm
  have hloop : (hX₀.morseContinuationEvaluation φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ
      p r u).toPath = (γ.map θ.continuous).cast (hθφ p).symm (hθ r).symm := by
    ext t
    rw [MooreLoopSpace.toPath_apply, toMoorePath_morseContinuationEvaluation,
      morseContinuationPath_eq_map_of_apply_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu]
    simp [γ, δ]
  have hr' : (r : M') ∈ hX₁.flow.unstableSet r := hX₁.mem_unstableSet_self r.property
  have htransport : VectorBundleOrientationCover.transportSign
      (TangentSpace 𝓘(ℝ, E') : M' → Type _) (Fintype.card_fin _) γ
      (Φ.mapOrientation p (hX₀.unstableOrientation 𝔬₀ hp)) (hX₁.unstableOrientation 𝔬₁ hr) =
      VectorBundleOrientationCover.transportSign (TangentSpace 𝓘(ℝ, E') : M' → Type _)
        (Fintype.card_fin _) (Path.refl (φ u.val.1.val.1))
        (Φ.mapOrientation _ (unstableOrientationAt 𝔬₀ hf₀ hp hx))
        (unstableOrientationAt 𝔬₁ hf₁ hr hφx) := by
    rw [← unstableOrientationAt_self 𝔬₁ hf₁ hr hr', transportSign_cast
      (fun _ hb ↦ unstableOrientationAt 𝔬₁ hf₁ hr hb) (δ.map φ.continuous) hu hφx hr',
      VectorBundleOrientationCover.transportSign_def,
      VectorBundleOrientationCover.transportSign_def, Φ.orientationTransport_map_mapOrientation,
      ← unstableOrientationAt_self 𝔬₀ hf₀ hp (hX₀.mem_unstableSet_self p.property),
      orientationTransport_unstableOrientationAt 𝔬₀ hf₀ hp δ hδ _ hx,
      VectorBundleOrientationCover.orientationTransport_refl, Equiv.refl_apply]
  rw [RankOneLocalSystem.orientation_ρ_apply, MooreLoopSpace.fundamentalGroupHom_apply, map_inv,
    Int.units_inv_eq_self, hloop,
    Manifold.OrientationCover.orientationCharacter_eq_orientationCharacter_tangentSpace
      (E := E') (M := M') hd y₀]
  exact congrArg _ ((VectorBundleOrientationCover.orientationCharacter_fromPath_map_eq_mul
    (Fintype.card_fin _) K (hθφ p) (hθ r) γ _ _ o₁).trans (by rw [htransport]; rfl))

end Holonomy

/-! ### The count of the configurations into a maximum -/

section Count

variable [CompactSpace M'] {ι : Type*} [Countable ι] {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {φ : C(M, M')} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} (h : IsMorseSmaleMap hX₀ hX₁ φ)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  {hf₁ : IsMorse 𝓘(ℝ, E') f₁} {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
  {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀) {θ : C(M', M')} {y₀ : M'}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, M')) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  {d : ℕ} (hd : finrank ℝ E' = d) (Φ : Manifold.OrientationTrueLift 𝓘(ℝ, E) 𝓘(ℝ, E') φ)
  (K : (ContinuousMap.id M').Homotopy θ) (𝔬₀ : MorseOrientation f₀ X₀)
  (𝔬₁ : MorseOrientation f₁ X₁)
  (o₁ : Orientation ℝ (TangentSpace 𝓘(ℝ, E') y₀) (Fin (finrank ℝ E')))
  (hdim : finrank ℝ E = finrank ℝ E')

include h

/-- **The configurations into a maximum, counted with holonomy.** Let `p` and `r` be critical points
of top index of `f₀` and `f₁`, and let the `0`-chain of `T` give every configuration from `p` to
`r`, ending at `x`, the sign of `d_x φ` for the unstable orientations of `W^u(p)` and `W^u(r)`
(`unstableCellSign`). Then the count of these configurations with holonomy in the orientation local
system of `M'` is `ε₀(p) ε₁(r)` times the sum of the local signs of the orientation-true lift `Φ` at
their ends, where `ε₀` and `ε₁` are the pulled back and the twisted fundamental signs. -/
theorem IsMorseSmaleMap.morseHolonomyCount_orientation_eq {p : criticalPoints 𝓘(ℝ, E) f₀}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E) {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E')
    (hT : ∀ (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)
      (hx : u.val.1.val.1 ∈ hX₀.flow.unstableSet p)
      (hφx : φ u.val.1.val.1 ∈ hX₁.flow.unstableSet r),
      NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) u =
        (unstableCellSign 𝔬₀ hf₀ hp 𝔬₁ hf₁ hr hdim φ hx hφx : R)) :
    hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T
        (RankOneLocalSystem.orientation R hd y₀) p r =
      hX₀.pullbackFundamentalSign hθ₀ hθφ g hg H hd Φ K 𝔬₀ o₁ R hp *
        (hX₁.twistedFundamentalSign 𝔬₁ K hθ o₁ hr : ℤ) *
        (∑ᶠ u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r,
          Φ.sign hdim u.val.1.val.1 : ℤ) := by
  have hfin : (φ ⁻¹' {(r : M')}).Finite :=
    (h.isRegularValue_of_manifoldMorseIndex_eq_finrank r.property hr).finite_preimage hdim
      φ.continuous
  obtain ⟨Ψ, hΨ⟩ := h.exists_homeomorph_morseContinuationSpace_unstableSet_inter_preimage_singleton
    h₀ h₁ hf₀ hdim hr (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) (p := p)
  have : Finite ↥(hX₀.flow.unstableSet p ∩ φ ⁻¹' {(r : M')}) :=
    (hfin.subset inter_subset_right).to_subtype
  have := Finite.of_equiv _ Ψ.toEquiv.symm
  have := Fintype.ofFinite (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)
  rw [morseHolonomyCount_def, Finsupp.sum_fintype _ _ (by simp), finsum_eq_sum_of_fintype,
    pullbackFundamentalSign_def, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  -- The configuration `u` ends at a point `x` of `W^u(p)` with `φ x = r`.
  have hx : u.val.1.val.1 ∈ hX₀.flow.unstableSet p := hΨ u ▸ (Ψ u).property.1
  have hu : φ u.val.1.val.1 = r := hΨ u ▸ (Ψ u).property.2
  have hφx : φ u.val.1.val.1 ∈ hX₁.flow.unstableSet r := by
    rw [hu]
    exact hX₁.mem_unstableSet_self r.property
  rw [hT u hx hφx, orientation_ρ_morseContinuationEvaluation h₀ h₁ hc₀ hc₁ hdense₀ hdense₁ hθφ hθ hd
    Φ K 𝔬₀ 𝔬₁ o₁ hp hr u hx hu hφx,
    ← map_inv (Units.map (Int.castRingHom R).toMonoidHom), Int.units_inv_eq_self,
    ← transportSign_refl_mul_linearMapSign Φ hdim
      (unstableOrientationAt 𝔬₀ hf₀ hp hx) (unstableOrientationAt 𝔬₁ hf₁ hr hφx),
    ← unstableCellSign_def]
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
    Int.coe_castRingHom, Int.cast_mul]
  ring

/-- **The sum over a fibre, counted with holonomy, is the degree of the orientation-true lift.** Let
`M'` be connected, let `r` be a critical point of top index of `f₁`, and let the `0`-chains of `T`
give every configuration into `r` from a critical point `p` of top index, ending at `x`, the sign of
`d_x φ` for the unstable orientations. Let `s` be a function on the critical points of `f₀` which is
the pulled back fundamental sign at those of top index. Then `∑ p, n(p, r) s(p)` is the degree of
`Φ` times the twisted fundamental sign of `r`, where `n(p, r)` is the count with holonomy in the
orientation local system of `M'`: no configuration into `r` leaves a critical point of smaller
index, and the configurations into `r` are the points of the fibre `φ⁻¹{r}`. -/
theorem IsMorseSmaleMap.sum_morseHolonomyCount_orientation_mul_eq_degree [ConnectedSpace M']
    {r : criticalPoints 𝓘(ℝ, E') f₁} (hr : manifoldMorseIndex 𝓘(ℝ, E') f₁ r = finrank ℝ E')
    (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E)
      (u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r)
      (hx : u.val.1.val.1 ∈ hX₀.flow.unstableSet p)
      (hφx : φ u.val.1.val.1 ∈ hX₁.flow.unstableSet r),
      NormalizedCubicalChain.zeroEquiv _ R (T.chain p r 0) u =
        (unstableCellSign 𝔬₀ hf₀ hp 𝔬₁ hf₁ hr hdim φ hx hφx : R))
    {s : criticalPoints 𝓘(ℝ, E) f₀ → R}
    (hs : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E),
      s p = hX₀.pullbackFundamentalSign hθ₀ hθφ g hg H hd Φ K 𝔬₀ o₁ R hp) :
    ∑ p, hX₀.morseHolonomyCount φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T
        (RankOneLocalSystem.orientation R hd y₀) p r * s p =
      (Φ.degree hdim : R) * (hX₁.twistedFundamentalSign 𝔬₁ K hθ o₁ hr : ℤ) := by
  rw [Φ.degree_eq_finsum_sign hdim
      (h.isRegularValue_of_manifoldMorseIndex_eq_finrank r.property hr),
    ← h.sum_finsum_morseContinuationSpace_eq_finsum_mem_preimage_singleton h₀ h₁ hf₀ hdim hr
      (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁), Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = finrank ℝ E
  · have hsq := congrArg Units.val
      (hX₀.pullbackFundamentalSign_mul_self hθ₀ hθφ g hg H hd Φ K 𝔬₀ o₁ R hp)
    rw [Units.val_mul, Units.val_one] at hsq
    rw [h.morseHolonomyCount_orientation_eq h₀ h₁ hf₀ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H T hd
      Φ K 𝔬₀ 𝔬₁ o₁ hdim hp hr (hT p hp), hs p hp]
    linear_combination ((hX₁.twistedFundamentalSign 𝔬₁ K hθ o₁ hr : ℤ) : R) *
      (∑ᶠ u : hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ p r,
        Φ.sign hdim u.val.1.val.1 : ℤ) * hsq
  · -- The index of `p` is too small for a configuration into `r`.
    have hlt : manifoldMorseIndex 𝓘(ℝ, E) f₀ p < manifoldMorseIndex 𝓘(ℝ, E') f₁ r :=
      ((manifoldMorseIndex_le_finrank.lt_of_ne hp).trans_eq hdim).trans_eq hr.symm
    have := h.isEmpty_morseContinuationSpace h₀ h₁ hf₀ (hf₁ := hf₁) (c₀ := c₀) (c₁ := c₁) hlt
    rw [hX₀.morseHolonomyCount_eq_zero_of_chain_eq_zero φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁
      hθ₀ hθφ hθ g hg H T _ (by rw [Subsingleton.elim (T.chain p r) 0, DirectSum.zero_apply]),
      finsum_of_isEmpty, Int.cast_zero, zero_mul, zero_mul]

end Count

end IsAdaptedPseudoGradient

end TauCeti
