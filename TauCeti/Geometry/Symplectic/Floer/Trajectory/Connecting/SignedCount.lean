/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.AsymptoticMap.Sign
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.InfinitesimalTranslation

/-!
# Counting connecting trajectories with signs

Let `(J, H)` be Floer data and let `K` be a set in a symplectic vector space. The Floer matrix
`TauCeti.SymplecticForm.floerMatrix` counts modulo two the connecting trajectories in `K`, up to
translation, between one-periodic orbits of consecutive degree. This file lifts the count to the
integers. The datum needed is, for every pair of orbits `x`, `y`, a continuous orientation `o x y`
of the linearized Floer operators along the maps of the cylinder from `x` to `y`
(`TauCeti.SymplecticForm.AsymptoticMap.FloerOrientation`). Each trajectory `u` then has a sign,
comparing `o x y` at `u` with the orientation given by the infinitesimal translation `∂s u`. The
sign only depends on `u` up to translation (`TauCeti.SymplecticForm.ConnectingModuliSpace.sign`),
and the entry of the integral matrix `TauCeti.SymplecticForm.signedFloerMatrix` at `(x, y)` is the
sum of the signs.

For regular data and nondegenerate orbits:

* orientations `o x y` exist (`TauCeti.SymplecticForm.nonempty_floerOrientation_periodicOrbitsIn`);
* the trajectories counted are rigid
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_isRigid`), so the opposite orientation
  gives them the opposite sign;
* two choices of orientations give the same entries up to sign
  (`TauCeti.SymplecticForm.signedFloerMatrix_apply_eq_or_eq_neg`);
* changing the orientations by signs `σ x`, `σ y` attached to the ends conjugates the matrix by the
  diagonal matrix of `σ` (`TauCeti.SymplecticForm.signedFloerMatrix_eq_diagonal_mul_mul_diagonal`).

For every choice of orientations, the reduction of the integral matrix modulo two is the Floer
matrix (`TauCeti.SymplecticForm.signedFloerMatrix_map_castRingHom`).

For an arbitrary choice of orientations the integral matrix need not square to zero. That needs the
orientations to be compatible with gluing of trajectories, which is not assumed here.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2.
-/

public section

noncomputable section

open Filter Function Set Topology Matrix
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The **sign of a connecting trajectory modulo translation**, for a continuous orientation of the
linearized Floer operators along the maps with the same ends: the sign
`TauCeti.SymplecticForm.AsymptoticMap.floerSign` of a representative. -/
def ConnectingModuliSpace.sign {x₀ x₁ : ℝ → V} (hp : 2 < p) (hpt : p ≠ ∞)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (o : AsymptoticMap.FloerOrientation ω H J x₀ x₁ p) :
    ω.ConnectingModuliSpace H J K x₀ x₁ → ℤˣ :=
  Quotient.lift (fun u ↦ AsymptoticMap.floerSign o u.val) fun u v huv ↦ by
    obtain ⟨c, hc⟩ := ConnectingModuliSpace.mk_eq_mk_iff.1 (Quotient.sound huv)
    rw [← AsymptoticMap.floerSign_comp_add_right hp hpt hH hJ o v.val c]
    exact congrArg _ (funext fun z ↦ (hc z).symm)

/-- The sign of the class of a trajectory is the sign of the trajectory. -/
@[simp]
theorem ConnectingModuliSpace.sign_mk {x₀ x₁ : ℝ → V} (hp : 2 < p) (hpt : p ≠ ∞)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (o : AsymptoticMap.FloerOrientation ω H J x₀ x₁ p)
    (u : ω.connectingTrajectorySpace H J K x₀ x₁) :
    sign hp hpt hH hJ o (Quotient.mk _ u : ω.ConnectingModuliSpace H J K x₀ x₁) =
      AsymptoticMap.floerSign o u.val :=
  (rfl)

variable (K) in
/-- **The integral Floer matrix** on the one-periodic orbits in `K`, read by rows, for a choice of
continuous orientations `o x y` of the linearized Floer operators. The entry at `(x, y)` is the sum
of the signs of the connecting trajectories in `K` from `x` to `y`, up to translation, if the degree
of `y` is that of `x` plus one, and zero otherwise.

The sum is a `finsum`, which is zero for an infinite moduli space; for smooth regular data the
moduli spaces counted here are finite, by
`TauCeti.SymplecticForm.finite_connectingModuliSpace_of_floerDegree_eq_add_one`. -/
def signedFloerMatrix (hp : 2 < p) (hpt : p ≠ ∞) (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (o : ∀ x y : ω.periodicOrbitsIn H K, AsymptoticMap.FloerOrientation ω H J x y p) :
    Matrix (ω.periodicOrbitsIn H K) (ω.periodicOrbitsIn H K) ℤ :=
  Matrix.of fun x y ↦ if floerDegree hH y = floerDegree hH x + 1 then
    ∑ᶠ m : ω.ConnectingModuliSpace H J K x y,
      (ConnectingModuliSpace.sign hp hpt hH hJ (o x y) m : ℤ) else 0

variable {hp : 2 < p} {hpt : p ≠ ∞} {hH : ContDiff ℝ 2 (uncurry H)}
  {hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)}
  {o : ∀ x y : ω.periodicOrbitsIn H K, AsymptoticMap.FloerOrientation ω H J x y p}
  {x y : ω.periodicOrbitsIn H K}

/-- The entry of the integral Floer matrix at `(x, y)`, for orbits of any degrees. -/
theorem signedFloerMatrix_apply :
    ω.signedFloerMatrix K hp hpt hH hJ o x y = if floerDegree hH y = floerDegree hH x + 1 then
      ∑ᶠ m : ω.ConnectingModuliSpace H J K x y,
        (ConnectingModuliSpace.sign hp hpt hH hJ (o x y) m : ℤ) else 0 :=
  (rfl)

/-- Between orbits of consecutive degree, the entry of the integral Floer matrix is the sum of the
signs of the connecting trajectories modulo translation. -/
theorem signedFloerMatrix_apply_of_floerDegree_eq (h : floerDegree hH y = floerDegree hH x + 1) :
    ω.signedFloerMatrix K hp hpt hH hJ o x y = ∑ᶠ m : ω.ConnectingModuliSpace H J K x y,
      (ConnectingModuliSpace.sign hp hpt hH hJ (o x y) m : ℤ) := by
  rw [signedFloerMatrix_apply, ite_eq_left h]

/-- The entry of the integral Floer matrix vanishes unless the degree increases by one. -/
theorem signedFloerMatrix_apply_of_floerDegree_ne (h : floerDegree hH y ≠ floerDegree hH x + 1) :
    ω.signedFloerMatrix K hp hpt hH hJ o x y = 0 := by
  rw [signedFloerMatrix_apply, ite_eq_right h]

/-- **The integral Floer differential raises the degree by one.** This is the hypothesis on degrees
of `TauCeti.gradedMatrixComplex`. -/
theorem floerDegree_eq_add_one_of_signedFloerMatrix_ne_zero
    (h : ω.signedFloerMatrix K hp hpt hH hJ o x y ≠ 0) :
    floerDegree hH y = floerDegree hH x + 1 :=
  not_imp_comm.1 signedFloerMatrix_apply_of_floerDegree_ne h

/-- **The integral Floer matrix reduces modulo two to the Floer matrix**, for every choice of
orientations. -/
theorem signedFloerMatrix_map_castRingHom :
    (ω.signedFloerMatrix K hp hpt hH hJ o).map (Int.castRingHom (ZMod 2)) =
      ω.floerMatrix J K hH := by
  ext x y
  rw [Matrix.map_apply, signedFloerMatrix_apply, floerMatrix_apply]
  split_ifs
  · exact Int.cast_finsum_units (ZMod 2) _
  · simp

end Defs

section Regular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F}
  {K : Set F} {L : ℝ≥0}

/-- **Regular trajectories of index one are rigid.** Let `u` be a nonstationary connecting
trajectory between nondegenerate one-periodic orbits whose Conley–Zehnder indices differ by one. If
the linearized operator `D_u : W^{1,2} → L²` is surjective, then for every `2 < p < ∞` the map `u`
is a rigid asymptotic map: `D_u` is surjective on `W^{1,p}`, with kernel spanned by `∂s u`. -/
theorem IsConnectingTrajectory.exists_isRigid {x₀ x₁ : ℝ → F} {u : ℝ × ℝ → F}
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hns : ∃ s t, u (s, t) ≠ u (0, t))
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hμ : ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₁ t).continuousAt) =
      ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt) + 1)
    (hsurj : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ w : AsymptoticMap ω H x₀ x₁, ⇑w = u ∧ w.IsRigid J p := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨r, hb⟩ := h.exists_closedBall
  have hK := isCompact_closedBall (0 : F) r
  have hJt : ∀ t, ∀ x ∈ Metric.closedBall (0 : F) r, ω.Tames (J t x) := fun t x _ ↦ (hJc t x).tames
  obtain ⟨hδ₀, hδ₁⟩ := hb.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁
    hnd₁
  have hs := (h.surjective_floerSobolevOperator_iff hω hH hHper hJ hJper hJc hL hx₀ hnd₀ hx₁ hnd₁
    le_rfl ENNReal.ofNat_ne_top hp.le hpt).1 hsurj
  have h1 := h.finrank_ker_floerSobolevOperator_eq_one hω hH hHper hJ hJper hJc hL hx₀ hnd₀ hx₁
    hnd₁ hμ hsurj hp.le hpt
  let w : AsymptoticMap ω H x₀ x₁ := ⟨u, h.contDiff_nat 2, h.periodic, h.tendstoUniformly_atBot,
    h.tendstoUniformly_atTop, hδ₀, hδ₁⟩
  have := ((isFredholm_iff_finite_ker_coker _).1
    (w.isFredholm_floerSobolevOperator hω hH hHper hJ hJper hJc hL hx₀ h.left_periodic hnd₀ hx₁
      h.right_periodic hnd₁ hp.le hpt)).1
  obtain ⟨ξ, hξ, hξu⟩ := hb.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hp hpt hH
    hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
    (by rw [LinearMap.range_eq_top.2 hs]; exact isClosed_univ)
  exact ⟨w, rfl, hs, h1, ⟨ξ, hξ, congrFun hξu⟩, h.exists_fderiv_apply_one_zero_ne_zero hns⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : 2 < p} {hpt : p ≠ ∞} {hH₂ : ContDiff ℝ 2 (uncurry H)}
  {hJ₁ : ContDiff ℝ 1 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)}
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hHper : Periodic H 1) (hJper : Periodic J 1)
  (hJc : ∀ t x, ω.Compatible (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
  (hH : ContDiff ℝ 3 (uncurry H))
  (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))

include hω hHper hJper hJc hnd hreg hH hJ

/-- For regular data and orbits of consecutive degree, the opposite orientation gives every
connecting trajectory the opposite sign. -/
theorem ConnectingModuliSpace.sign_neg {x y : ω.periodicOrbitsIn H K}
    (h : floerDegree hH₂ y = floerDegree hH₂ x + 1)
    (o : AsymptoticMap.FloerOrientation ω H J x y p) (m : ω.ConnectingModuliSpace H J K x y) :
    sign hp hpt hH₂ hJ₁ (-o) m = -sign hp hpt hH₂ hJ₁ o m := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep m
  have hndw (w : ω.periodicOrbitsIn H K) := hnd _ (periodicOrbitsIn.periodic w)
    (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
  have hu := isConnectingTrajectory_val u
  have hxy : (x : ℝ → F) ≠ y := fun hxy ↦ by
    rw [Subtype.ext hxy] at h
    omega
  have hns := hu.exists_apply_ne_apply_zero hxy
  have hμ : ω.orbitConleyZehnderIndex hH₂ (periodicOrbitsIn.continuous y) =
      ω.orbitConleyZehnderIndex hH₂ (periodicOrbitsIn.continuous x) + 1 := by
    rw [← intCast_floerDegree hH₂ hL x (hndw x), ← intCast_floerDegree hH₂ hL y (hndw y), h]
    push_cast
    rfl
  obtain ⟨w, hw, hr⟩ := hu.exists_isRigid hns hω hH hHper hJ hJper hJc hL
    (periodicOrbitsIn.hasDerivAt x) (hndw x) (periodicOrbitsIn.hasDerivAt y) (hndw y) hμ
    (hreg _ _ _ hu hns) hp hpt
  rw [sign_mk, sign_mk, ← hw, AsymptoticMap.floerSign_neg o hr]

omit hreg in
/-- **Orientations exist.** If the one-periodic orbits in `K` are nondegenerate, the linearized
Floer operators along the maps from `x` to `y` have a continuous orientation for all orbits `x`, `y`
in `K`. -/
theorem nonempty_floerOrientation_periodicOrbitsIn (hp : 2 < p) (hpt : p ≠ ∞) :
    Nonempty (∀ x y : ω.periodicOrbitsIn H K, AsymptoticMap.FloerOrientation ω H J x y p) := by
  have hndw (w : ω.periodicOrbitsIn H K) := hnd _ (periodicOrbitsIn.periodic w)
    (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
  exact ⟨fun x y ↦ (AsymptoticMap.FloerOrientation.nonempty hω hH hHper hJ hJper hJc hL
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.periodic x) (hndw x)
    (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.periodic y) (hndw y) hp.le hpt).some⟩

/-- For regular data, replacing the orientation for the ends `x`, `y` by its opposite negates the
entry of the integral Floer matrix at `(x, y)`. -/
theorem signedFloerMatrix_apply_of_eq_neg
    {o o' : ∀ x y : ω.periodicOrbitsIn H K, AsymptoticMap.FloerOrientation ω H J x y p}
    {x y : ω.periodicOrbitsIn H K} (ho : o' x y = -o x y) :
    ω.signedFloerMatrix K hp hpt hH₂ hJ₁ o' x y = -ω.signedFloerMatrix K hp hpt hH₂ hJ₁ o x y := by
  by_cases h : floerDegree hH₂ y = floerDegree hH₂ x + 1
  · have hneg := ConnectingModuliSpace.sign_neg (hp := hp) (hpt := hpt) (hJ₁ := hJ₁) hω hHper hJper
      hJc hL hnd hreg hH hJ h (o x y)
    simp only [signedFloerMatrix_apply_of_floerDegree_eq h, ho, hneg, Units.val_neg,
      finsum_neg_distrib]
  · rw [signedFloerMatrix_apply_of_floerDegree_ne h, signedFloerMatrix_apply_of_floerDegree_ne h,
      neg_zero]

/-- **The entries do not depend on the orientations, up to sign.** For regular data, the entries at
`(x, y)` of the integral Floer matrices of two choices of orientations are equal or opposite. -/
theorem signedFloerMatrix_apply_eq_or_eq_neg
    (o o' : ∀ x y : ω.periodicOrbitsIn H K, AsymptoticMap.FloerOrientation ω H J x y p)
    (x y : ω.periodicOrbitsIn H K) :
    ω.signedFloerMatrix K hp hpt hH₂ hJ₁ o' x y = ω.signedFloerMatrix K hp hpt hH₂ hJ₁ o x y ∨
      ω.signedFloerMatrix K hp hpt hH₂ hJ₁ o' x y =
        -ω.signedFloerMatrix K hp hpt hH₂ hJ₁ o x y := by
  refine (AsymptoticMap.FloerOrientation.eq_or_eq_neg hH₂ hJ₁ (o' x y) (o x y)).imp (fun ho ↦ ?_)
    (signedFloerMatrix_apply_of_eq_neg hω hHper hJper hJc hL hnd hreg hH hJ)
  rw [signedFloerMatrix_apply, signedFloerMatrix_apply, ho]

/-- **Changing the orientations at the ends conjugates the integral Floer matrix.** Let `σ` be a
choice of a sign for every orbit in `K`. For regular data, changing the orientation for the ends
`x`, `y` by the sign `σ x * σ y`, that is, reversing it when `σ x ≠ σ y`, conjugates the integral
Floer matrix by the diagonal matrix of `σ`. In particular reversing the orientations attached to one
orbit gives an isomorphic matrix. -/
theorem signedFloerMatrix_eq_diagonal_mul_mul_diagonal
    [Fintype (ω.periodicOrbitsIn H K)] [DecidableEq (ω.periodicOrbitsIn H K)]
    {o o' : ∀ x y : ω.periodicOrbitsIn H K, AsymptoticMap.FloerOrientation ω H J x y p}
    (σ : ω.periodicOrbitsIn H K → ℤˣ)
    (ho : ∀ x y, o' x y = if σ x = σ y then o x y else -o x y) :
    ω.signedFloerMatrix K hp hpt hH₂ hJ₁ o' = diagonal (fun x ↦ (σ x : ℤ)) *
      ω.signedFloerMatrix K hp hpt hH₂ hJ₁ o * diagonal fun x ↦ (σ x : ℤ) := by
  ext x y
  rw [mul_diagonal, diagonal_mul]
  have ho' := ho x y
  split_ifs at ho' with hσ
  · rw [signedFloerMatrix_apply, signedFloerMatrix_apply, ho', hσ, mul_right_comm, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_mul]
  · rw [signedFloerMatrix_apply_of_eq_neg hω hHper hJper hJc hL hnd hreg hH hJ ho',
      Int.units_ne_iff_eq_neg.1 hσ, Units.val_neg, neg_mul, neg_mul, mul_right_comm,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end Regular

end TauCeti.SymplecticForm
