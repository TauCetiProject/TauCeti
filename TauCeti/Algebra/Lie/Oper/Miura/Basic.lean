/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.Lie.Oper.Coordinate
import TauCeti.Algebra.Lie.Weights.BaseChange
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.Derivation.LogDeriv

/-!
# Miura opers and the Miura transformation

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero, and let `𝔤₀` be the centralizer of `h`. For the principal triple of a split
semisimple Lie algebra, `𝔤₀` is the Cartan subalgebra `H`
(`RootPairing.Base.eigenspace_ad_twoWeylVector_flip_zero`), and the elements of nonnegative weight
form the Borel subalgebra `𝔟`. Let `(B, δ)` be a commutative differential `K`-algebra.

A **Miura oper** is an oper with a second reduction, to the opposite Borel subalgebra `𝔟₋`, which is
horizontal and in generic position to the first one. On the trivial torsor the second reduction is
given by a gauge transformation by `exp x`, with `x ∈ B ⊗ 𝔫`, that carries the oper `δ + a` to a
connection with coefficients in `𝔟₋`. The result has coefficients in `(f + 𝔟) ∩ 𝔟₋ = f + H`
(`IsSl2Triple.mem_layer_zero_neg_iff_sub_mem_eigenspace_zero`), so it is a connection `δ + f + u`
with `u ∈ B ⊗ H`. The **Miura transformation** sends `u` to the coordinate
`t.miura δ u ∈ B ⊗ ker (ad e)` of the Drinfeld–Sokolov normal form of `δ + f + u`. This file defines
it for an arbitrary `sl₂` triple, with `H` replaced by `𝔤₀`, and studies three of its features.

* **Fibres.** The gauge transformations by `exp x`, with `x` of weight at least `2`, that carry
  `δ + a` to a connection with coefficients of nonpositive weight correspond to the solutions
  `u ∈ B ⊗ 𝔤₀` of the equation `t.miura δ u = q`, where `δ + f + q` is the normal form of `δ + a`
  (`IsSl2Triple.bijOn_expGauge_sub`). For a principal triple, and more generally if `1` is not an
  eigenvalue of `ad h`, these gauge transformations are the Miura structures on the oper `δ + a`.
* **Changes of coordinate.** Under a change of coordinate with derivative `v`, the connection
  `δ + f + u` becomes `δ' + f + v σ(u) - (δ' v / v) ρ` with `ρ = h / 2`. Hence `u` transforms like a
  connection on a torsor for the torus, twisted by the cocharacter `ρ^∨` in the principal case, and
  not like a one-form. The Miura transformation intertwines this action with the action on
  canonical representatives of opers, in which the Schwarzian occurs
  (`IsSl2Triple.operPullback_miura`).
* **Simple roots.** Let `x` be a simple root vector of root `α`, scaled so that `[x, f] = α^∨`. The
  gauge transformation by `exp (s x)` carries `δ + f + u` to
  `δ + f + u + s α^∨ - (δ s + α(u) s + s ^ 2) x`, which again has the form `δ + f + u'` exactly when
  `s` solves the Riccati equation `δ s + α(u) s + s ^ 2 = 0`
  (`IsSl2Triple.expGauge_smul_one_tmul_sub_mem_eigenspace_zero_iff`). In that case `u` and
  `u + s α^∨` have the same Miura transform (`IsSl2Triple.miura_add_smul_one_tmul_coroot`). To first
  order the equation is `δ s = -α(u) s`, whose solution is the exponential of `-∫ α(u)`, and
  `u ↦ u + ε s α^∨` is the first-order flow of the classical screening operator of `α`
  (`IsSl2Triple.miura_add_mul_smul_one_tmul_coroot`).

For `u = -s h` the Miura transform is `(s ^ 2 - δ s) e` (`IsSl2Triple.miura_neg_smul_one_tmul_h`).
This is the classical Miura transformation, which carries solutions of the modified KdV equation to
solutions of the KdV equation.

## Main definitions

* `IsSl2Triple.miura`: the Miura transformation.

## Main results

* `IsSl2Triple.miura_mem_ker_ad_e` and `IsSl2Triple.map_miura`: on the elements of nonnegative
  weight its values are canonical representatives, and it is natural in the differential algebra.
* `IsSl2Triple.extendScalars_map_miura`: it is natural in the differential algebra and in the Lie
  algebra.
* `IsSl2Triple.miura_eq_sum_normalFormCoordinates`: its values in the coordinates of a basis of
  `ker (ad e)`.
* `IsSl2Triple.miura_eq_miura_iff_existsUnique`: for `u` of nonnegative weight, `u` and `u'` have
  the same Miura transform exactly when a unique exponential gauge transformation relates their
  connections.
* `IsSl2Triple.bijOn_expGauge_sub`: the points of a fibre in `B ⊗ 𝔤₀` as gauge transformations. For
  a principal triple these are the Miura structures on an oper.
* `IsSl2Triple.operPullback_miura` and `IsSl2Triple.operCoordChange_miura`: compatibility with
  changes of coordinate.
* `IsSl2Triple.miura_add_smul_one_tmul_lie` and
  `IsSl2Triple.expGauge_smul_one_tmul_sub_mem_eigenspace_zero_iff`: the Riccati equation.
* `IsSl2Triple.miura_add_smul_one_tmul_coroot` and
  `IsSl2Triple.miura_add_mul_smul_one_tmul_coroot`: the gauge transformations and the infinitesimal
  ones along a simple root.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.2.1, Proposition 8.2.2, and §8.2.3.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
-/

public section

open LieAlgebra TauCeti
open scoped TensorProduct

namespace IsSl2Triple

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f)
  {B : Type*} [CommRing B] [Algebra K B] (δ : Derivation K B B)

/-! ### The Miura transformation -/

/-- **The Miura transformation.** The normal form of the connection `δ + f + u` is
`δ + f + t.miura δ u` (`IsSl2Triple.one_tmul_f_add_miura`). The connections of Miura opers are those
with `u ∈ B ⊗ 𝔤₀`, where `𝔤₀` is the centralizer of `h`; for a principal triple it is the Cartan
subalgebra. The value is meaningful for all `u` of nonnegative weight. -/
noncomputable def miura (u : B ⊗[K] 𝔤) : B ⊗[K] 𝔤 :=
  t.normalForm δ (1 ⊗ₜ f + u) - 1 ⊗ₜ f

theorem miura_def (u : B ⊗[K] 𝔤) : t.miura δ u = t.normalForm δ (1 ⊗ₜ f + u) - 1 ⊗ₜ f :=
  (rfl)

/-- The normal form of the connection `δ + f + u` is `δ + f + t.miura δ u`. -/
theorem one_tmul_f_add_miura (u : B ⊗[K] 𝔤) :
    1 ⊗ₜ f + t.miura δ u = t.normalForm δ (1 ⊗ₜ f + u) := by
  rw [miura_def, add_sub_cancel]

/-- The Miura transform of an element of nonnegative weight is a canonical representative. -/
theorem miura_mem_ker_ad_e {u : B ⊗[K] 𝔤}
    (hu : u ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    t.miura δ u ∈ (ad K 𝔤 e).ker.baseChange B :=
  t.normalForm_sub_mem_ker_ad_e δ (by rwa [add_sub_cancel_left])

/-- The Miura transformation fixes the canonical representatives. -/
@[simp]
theorem miura_eq_self_of_mem_ker_ad_e {q : B ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    t.miura δ q = q := by
  rw [miura_def, t.normalForm_eq_self_of_sub_mem_ker_ad_e δ (by rwa [add_sub_cancel_left]),
    add_sub_cancel_left]

/-- The Miura transform of `0` is `0`. -/
theorem miura_zero : t.miura δ (0 : B ⊗[K] 𝔤) = 0 :=
  t.miura_eq_self_of_mem_ker_ad_e δ (zero_mem _)

/-- **The classical Miura transformation.** The Miura transform of `-s h` is `(s ^ 2 - δ s) e`. -/
theorem miura_neg_smul_one_tmul_h (s : B) :
    t.miura δ (-(s • 1 ⊗ₜ h)) = (s ^ 2 - δ s) • 1 ⊗ₜ e := by
  have he : (1 : B) ⊗ₜ[K] e ∈ (ad K 𝔤 e).ker.baseChange B :=
    Submodule.tmul_mem_baseChange_of_mem 1 (by simp)
  have hexp : (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (s • 1 ⊗ₜ e)
      (1 ⊗ₜ f + -(s • 1 ⊗ₜ h)) = 1 ⊗ₜ f + (s ^ 2 - δ s) • 1 ⊗ₜ e := by
    have hs := t.expGauge_smul_one_tmul_e δ s (zero_mem _)
    rw [add_zero] at hs
    rw [← sub_eq_add_neg, hs]
    module
  have hx := t.normalForm_expGauge δ (a := 1 ⊗ₜ f + -(s • 1 ⊗ₜ h)) (x := s • 1 ⊗ₜ e)
    (by
      rw [add_sub_cancel_left]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1
        (LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero h (by simp)))))
    (Submodule.smul_mem _ _
      (Submodule.tmul_mem_baseChange_of_mem 1 t.e_mem_ofEigenspaceAd_layer_two))
  rw [miura_def, ← hx, hexp, ← miura_def,
    t.miura_eq_self_of_mem_ker_ad_e δ (Submodule.smul_mem _ _ he)]

/-- **Naturality** in the differential algebra and in the Lie algebra. Let `g : B → B'` be a map of
differential algebras, and let `φ : 𝔤 → 𝔤'` be a homomorphism of Lie algebras which carries
`(h, e, f)` to the `sl₂` triple `(h', e', f')`. If `u` has nonnegative weight, then `g ⊗ φ` carries
the Miura transform of `u` to the Miura transform of the image of `u`. -/
theorem extendScalars_map_miura {δ} {B' 𝔤' : Type*} [CommRing B'] [Algebra K B'] [LieRing 𝔤']
    [LieAlgebra K 𝔤'] [FiniteDimensional K 𝔤'] {δ' : Derivation K B' B'} {h' e' f' : 𝔤'}
    (t' : IsSl2Triple h' e' f') (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b)) (φ : 𝔤 →ₗ⁅K⁆ 𝔤')
    (hφe : φ e = e') (hφf : φ f = f') {u : B ⊗[K] 𝔤}
    (hu : u ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    ExtendScalars.map g φ (t.miura δ u) = t'.miura δ' (ExtendScalars.map g φ u) := by
  simp only [miura_def, map_sub, t.extendScalars_map_normalForm t' g hg φ hφe hφf (a := 1 ⊗ₜ f + u)
    (by rwa [add_sub_cancel_left]), map_add, ExtendScalars.map_apply_tmul, map_one, hφf]

/-- **Naturality.** Let `u` have nonnegative weight. A map `g : B → B'` of differential algebras
carries the Miura transform of `u` to the Miura transform of the image of `u`. -/
theorem map_miura {δ} {B' : Type*} [CommRing B'] [Algebra K B'] {δ' : Derivation K B' B'}
    (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b)) {u : B ⊗[K] 𝔤}
    (hu : u ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    ExtendScalars.map g LieHom.id (t.miura δ u) =
      t.miura δ' (ExtendScalars.map g LieHom.id u) :=
  t.extendScalars_map_miura t g hg _ (LieHom.id_apply e) (LieHom.id_apply f) hu

/-- **The Miura transform in coordinates.** For a family `a` of nonnegative weight, the coordinates
of the Miura transform of `∑ j, y j ⊗ a j` in a basis `p` of `ker (ad e)` are the coordinates of the
normal form of the connection `δ + f + ∑ j, y j ⊗ a j`. -/
theorem miura_eq_sum_normalFormCoordinates {μ ν : Type*} [Fintype μ] [Fintype ν]
    (p : Module.Basis ν K (ad K 𝔤 e).ker) {a : μ → 𝔤}
    (ha : ∀ j, a j ∈ (LieFiltration.ofEigenspaceAd K h).layer 0) (y : μ → B) :
    t.miura δ (∑ j, y j ⊗ₜ a j) =
      ∑ j, t.normalFormCoordinates δ p (sliceConnection f a y) j ⊗ₜ (p j : 𝔤) := by
  refine add_left_cancel (a := (1 : B) ⊗ₜ[K] f) ?_
  rw [t.one_tmul_f_add_miura, ← sliceConnection_def, ← sliceConnection_def]
  exact (t.sliceConnection_normalFormCoordinates δ p
    (sliceConnection_sub_mem_baseChange f ha y)).symm

/-! ### The fibres of the Miura transformation -/

/-- **The fibres are gauge orbits.** Let `u` have nonnegative weight. The elements `u` and `u'` have
the same Miura transform exactly when the connection `δ + f + u'` is the gauge transform of
`δ + f + u` by the exponential of an element of weight at least `2`. That element is then unique. -/
theorem miura_eq_miura_iff_existsUnique {u u' : B ⊗[K] 𝔤}
    (hu : u ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    t.miura δ u = t.miura δ u' ↔
      ∃! x, x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B ∧
        (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x (1 ⊗ₜ f + u) = 1 ⊗ₜ f + u' := by
  rw [miura_def, miura_def, sub_left_inj]
  exact t.normalForm_eq_normalForm_iff_existsUnique δ (by rwa [add_sub_cancel_left])

omit [FiniteDimensional K 𝔤] in
include t in
/-- **Opposite reductions of an oper.** Let `a - f` have nonnegative weight. The coefficients of the
connection `δ + a` have nonpositive weight exactly when `a - f` has weight zero. For a principal
triple this is the equality `(f + 𝔟) ∩ 𝔟₋ = f + H`. -/
theorem mem_layer_zero_neg_iff_sub_mem_eigenspace_zero {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    a ∈ ((LieFiltration.ofEigenspaceAd K (-h)).layer 0).baseChange B ↔
      a - 1 ⊗ₜ f ∈ ((ad K 𝔤 h).eigenspace 0).baseChange B := by
  have hf : f ∈ (LieFiltration.ofEigenspaceAd K (-h)).layer 0 :=
    (LieFiltration.ofEigenspaceAd K (-h)).antitone zero_le_two
      t.symm.e_mem_ofEigenspaceAd_layer_two
  have hinf := LieFiltration.ofEigenspaceAd_layer_inf_layer_neg (R := K) h 0
  rw [neg_zero, Int.cast_zero] at hinf
  rw [← hinf, Submodule.baseChange_inf_of_flat, Submodule.mem_inf, and_iff_right ha,
    Submodule.sub_mem_iff_left _ (Submodule.tmul_mem_baseChange_of_mem 1 hf)]

/-- **Miura structures on an oper.** Let `a - f` have nonnegative weight. The exponential gauge
transformations of weight at least `2` that carry `δ + a` to a connection with coefficients of
nonpositive weight correspond to the solutions `u ∈ B ⊗ 𝔤₀` of the equation `t.miura δ u = q`, where
`δ + f + q` is the normal form of `δ + a`: to `x` corresponds the `u` for which `exp x` carries
`δ + a` to `δ + f + u`.

If `1` is not an eigenvalue of `ad h`, for example for a principal triple, these gauge
transformations are the generic horizontal reductions to the opposite parabolic subalgebra. In
general such a reduction is given by an `x` of weight at least `1`, and the theorem describes only
those of weight at least `2`. -/
theorem bijOn_expGauge_sub {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    Set.BijOn (fun x ↦ (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a - 1 ⊗ₜ f)
      {x | x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B ∧
        (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a ∈
          ((LieFiltration.ofEigenspaceAd K (-h)).layer 0).baseChange B}
      {u | u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange B ∧
        t.miura δ u = t.normalForm δ a - 1 ⊗ₜ f} := by
  have hlayer {x : B ⊗[K] 𝔤}
      (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B) :=
    (expGauge_sub_mem_baseChange_layer_zero_iff zero_le_two
      t.f_mem_ofEigenspaceAd_layer_neg_two δ hx).2 ha
  refine ⟨fun x ⟨hx, hxa⟩ ↦ ⟨?_, ?_⟩, fun x ⟨hx, _⟩ y ⟨hy, _⟩ hxy ↦ ?_, fun u ⟨hu, hua⟩ ↦ ?_⟩
  · exact (t.mem_layer_zero_neg_iff_sub_mem_eigenspace_zero (hlayer hx)).1 hxa
  · rw [miura_def, add_sub_cancel, t.normalForm_expGauge δ ha hx]
  · refine t.eq_of_expGauge_sub_expGauge_mem_ker_ad_e δ ha hx hy ?_
    rw [sub_left_inj.1 hxy, sub_self]
    exact zero_mem _
  · rw [miura_def, sub_left_inj, eq_comm, t.normalForm_eq_normalForm_iff_existsUnique δ ha] at hua
    obtain ⟨x, ⟨hx, hxa⟩, -⟩ := hua
    have hxu : (Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a - 1 ⊗ₜ f = u := by
      rw [hxa, add_sub_cancel_left]
    exact ⟨x, ⟨hx, (t.mem_layer_zero_neg_iff_sub_mem_eigenspace_zero (hlayer hx)).2
      (hxu ▸ hu)⟩, hxu⟩

/-! ### Changes of coordinate -/

section Coordinate

variable (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))
  {B' : Type*} [CommRing B'] [Algebra K B']

omit [CharZero K] [FiniteDimensional K 𝔤] in
include t in
/-- **The transformation law of Miura connections.** For `u ∈ B ⊗ 𝔤₀`, the rescaled pullback of
`δ + f + u` is `δ' + f + v σ(u) - (δ' v / v) ρ`, where `ρ = h / 2`. -/
theorem connectionPullback_one_tmul_f_add_of_mem_eigenspace_zero (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') {u : B ⊗[K] 𝔤}
    (hu : u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange B) :
    connectionPullback hρ σ v δ' (1 ⊗ₜ f + u) =
      1 ⊗ₜ f + ((v : B') • ExtendScalars.map σ LieHom.id u -
        δ'.logDeriv (.ofMul v) • 1 ⊗ₜ ((2 : K)⁻¹ • h)) := by
  have := t.charZero_of_isInternal_eigenspace_ad_inv_two_smul_intCast hρ
  have hu' : u ∈ ((ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace ((0 : ℤ) : K)).baseChange B := by
    rwa [Int.cast_zero, map_smul, Module.End.eigenspace_smul_eq_div _ (inv_ne_zero two_ne_zero),
      zero_div]
  rw [t.connectionPullback_one_tmul_f_add, gradedPullback_of_mem_baseChange_eigenspace hρ σ v hu',
    zpow_zero, Units.val_one, one_smul, add_sub_assoc]

/-- **The Miura transformation and changes of coordinate.** Let `σ` satisfy the chain rule
`δ' (σ b) = v σ(δ b)`. For `u ∈ B ⊗ 𝔤₀`, the pullback of the canonical representative
`t.miura δ u` is the Miura transform of `v σ(u) - (δ' v / v) ρ`, where `ρ = h / 2`. -/
theorem operPullback_miura [Invertible (2 : B')] {δ : Derivation K B B} {δ' : Derivation K B' B'}
    {σ : B →ₐ[K] B'} {v : B'ˣ} (hσ : ∀ b, δ' (σ b) = v * σ (δ b)) {u : B ⊗[K] 𝔤}
    (hu : u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange B) :
    t.operPullback hρ σ v δ' (t.miura δ u) =
      t.miura δ' ((v : B') • ExtendScalars.map σ LieHom.id u -
        δ'.logDeriv (.ofMul v) • 1 ⊗ₜ ((2 : K)⁻¹ • h)) := by
  have hu' := Submodule.baseChange_mono B
    (LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero h) hu
  rw [miura_def t δ', ← t.connectionPullback_one_tmul_f_add_of_mem_eigenspace_zero hρ σ v δ' hu,
    t.normalForm_connectionPullback hρ hσ (by rwa [add_sub_cancel_left]), miura_def,
    add_sub_cancel_left]

open scoped LaurentSeries in
attribute [local instance 1100] HahnSeries.instAlgebra in
/-- **The Miura transformation and formal coordinates.** For a formal coordinate `φ` and
`u ∈ R((X)) ⊗ 𝔤₀`, the change of coordinate of the canonical representative `t.miura δ u`, with
`δ = d/dX`, is the Miura transform of `φ' u(φ) - (φ'' / φ') ρ`, where `ρ = h / 2`. -/
theorem operCoordChange_miura {R : Type*} [CommRing R] [Algebra K R] [Invertible (2 : R)]
    (φ : FormalCoordinate R) {u : R⸨X⸩ ⊗[K] 𝔤}
    (hu : u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange R⸨X⸩) :
    t.operCoordChange hρ φ (t.miura (relativeLaurentSeriesDerivation K R) u) =
      t.miura (relativeLaurentSeriesDerivation K R)
        ((φ.derivativeUnit : R⸨X⸩) • ExtendScalars.map
            (LaurentSeries.substAlgEquivRestrictScalars K φ).toAlgHom LieHom.id u -
          (relativeLaurentSeriesDerivation K R).logDeriv (.ofMul φ.derivativeUnit) •
            1 ⊗ₜ ((2 : K)⁻¹ • h)) := by
  rw [operCoordChange_apply]
  exact t.operPullback_miura hρ (fun b ↦ by
    simpa using φ.relativeLaurentSeriesDerivation_substAlgEquivRestrictScalars K b) hu

end Coordinate

/-! ### Gauge transformations along one root -/

/-- **Solutions of the Riccati equation do not change the Miura transform.** Let `x` have weight at
least `2` and satisfy `⁅⁅x, f⁆, x⁆ = 2 x`, let `u` have nonnegative weight and satisfy
`⁅u, x⁆ = c x`, and let `δ s + c s + s ^ 2 = 0`. Then `u + s ⁅x, f⁆` and `u` have the same Miura
transform, because the gauge transformation by `exp (s x)` relates their connections. -/
theorem miura_add_smul_one_tmul_lie {x : 𝔤} (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 2)
    (hxf : ⁅⁅x, f⁆, x⁆ = 2 • x) {u : B ⊗[K] 𝔤}
    (hu : u ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) {c : B}
    (hux : ⁅u, (1 : B) ⊗ₜ[K] x⁆ = c • 1 ⊗ₜ x) {s : B} (hs : δ s + c * s + s ^ 2 = 0) :
    t.miura δ (u + s • 1 ⊗ₜ ⁅x, f⁆) = t.miura δ u := by
  have hsx := Submodule.smul_mem _ s (Submodule.tmul_mem_baseChange_of_mem (1 : B) hx)
  have h := δ.expGauge_smul_one_tmul hxf hux
    (t.isNilpotent_ad_of_mem_baseChange_layer two_pos hsx)
  rw [hs, zero_smul, sub_zero, add_assoc] at h
  rw [miura_def, ← h, t.normalForm_expGauge δ (by rwa [add_sub_cancel_left]) hsx, miura_def]

include t in
/-- **The Riccati equation.** Let `x ≠ 0` have weight `2` and satisfy `⁅⁅x, f⁆, x⁆ = 2 x`, and let
`u ∈ B ⊗ 𝔤₀` satisfy `⁅u, x⁆ = c x`. The gauge transformation by `exp (s x)` carries the connection
`δ + f + u` to one of the same form, with coefficients in `f + B ⊗ 𝔤₀`, exactly when
`δ s + c s + s ^ 2 = 0`. -/
theorem expGauge_smul_one_tmul_sub_mem_eigenspace_zero_iff {x : 𝔤} (hx0 : x ≠ 0)
    (hx : ⁅h, x⁆ = 2 • x) (hxf : ⁅⁅x, f⁆, x⁆ = 2 • x) {u : B ⊗[K] 𝔤}
    (hu : u ∈ ((ad K 𝔤 h).eigenspace 0).baseChange B) {c : B}
    (hux : ⁅u, (1 : B) ⊗ₜ[K] x⁆ = c • 1 ⊗ₜ x) {s : B} :
    (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (s • 1 ⊗ₜ x) (1 ⊗ₜ f + u) - 1 ⊗ₜ f ∈
      ((ad K 𝔤 h).eigenspace 0).baseChange B ↔ δ s + c * s + s ^ 2 = 0 := by
  have hxE : x ∈ (ad K 𝔤 h).eigenspace 2 := by simp [hx, ofNat_smul_eq_nsmul]
  have hx2 : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 2 :=
    LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer h le_rfl (by simpa using hxE)
  -- Bracketing with `f` lowers the weight by `2`.
  have hxf0 : ⁅x, f⁆ ∈ (ad K 𝔤 h).eigenspace 0 := by
    rw [← lie_skew, neg_mem_iff]
    simpa [ad_eq_toEnd] using t.isSl2TripleOrZero.lie_mem_eigenspace_sub_two hxE
  rw [δ.expGauge_smul_one_tmul hxf hux (t.isNilpotent_ad_of_mem_baseChange_layer two_pos
      (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 hx2))),
    add_assoc, add_sub_assoc, add_sub_cancel_left, Submodule.sub_mem_iff_right _ (add_mem hu
      (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 hxf0)))]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, zero_smul]; exact zero_mem _⟩
  -- A multiple of `x` of weight `0` vanishes, since the eigenspaces of `ad h` at `0` and `2` are
  -- disjoint.
  have hdisj : Disjoint ((ad K 𝔤 h).eigenspace 0) ((ad K 𝔤 h).eigenspace 2) :=
    (ad K 𝔤 h).eigenspaces_iSupIndep.pairwiseDisjoint two_ne_zero.symm
  have hmem := Submodule.mem_inf.2 ⟨h0, Submodule.smul_mem _ _
    (Submodule.tmul_mem_baseChange_of_mem (1 : B) hxE)⟩
  rw [← Submodule.baseChange_inf_of_flat, hdisj.eq_bot, Submodule.baseChange_bot,
    Submodule.mem_bot] at hmem
  by_contra hs
  exact tmul_ne_zero hs hx0 (by simpa [TensorProduct.smul_tmul'] using hmem)

/-- **The infinitesimal transformation along a root.** In the situation of
`IsSl2Triple.miura_add_smul_one_tmul_lie`, let `ε` be a horizontal element with `ε ^ 2 = 0` and let
`s` solve the linear equation `δ s = -c s`. Then `u + ε s ⁅x, f⁆` and `u` have the same Miura
transform. -/
theorem miura_add_mul_smul_one_tmul_lie {x : 𝔤}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 2)
    (hxf : ⁅⁅x, f⁆, x⁆ = 2 • x) {u : B ⊗[K] 𝔤}
    (hu : u ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) {c : B}
    (hux : ⁅u, (1 : B) ⊗ₜ[K] x⁆ = c • 1 ⊗ₜ x) {ε s : B} (hε : ε ^ 2 = 0) (hδε : δ ε = 0)
    (hs : δ s = -(c * s)) :
    t.miura δ (u + (ε * s) • 1 ⊗ₜ ⁅x, f⁆) = t.miura δ u :=
  t.miura_add_smul_one_tmul_lie δ hx hxf hu hux (δ.riccati_mul_of_sq_eq_zero hε hδε
    (add_eq_zero_iff_eq_neg.2 hs))

end IsSl2Triple

/-! ### Simple roots -/

namespace IsSl2Triple

open LieAlgebra.IsKilling _root_.LieModule

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} {e f : 𝔤}
  (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  {B : Type*} [CommRing B] [Algebra K B] (δ : Derivation K B B)

/-- **Gauge transformations along a simple root.** Let `(2ρ^∨, e, f)` be a principal triple, let
`α_i` be a simple root and let `u ∈ B ⊗ H`. If `s` solves the Riccati equation
`δ s + α_i(u) s + s ^ 2 = 0`, then `u + s α_i^∨` and `u` have the same Miura transform. -/
theorem miura_add_smul_one_tmul_coroot (i : b.support) (u : B ⊗[K] H) {s : B}
    (hs : δ s + ((rootSystem H).root i).baseChange B u * s + s ^ 2 = 0) :
    t.miura δ (H.toSubmodule.subtype.baseChange B u +
        s • 1 ⊗ₜ (((rootSystem H).coroot i : H) : 𝔤)) =
      t.miura δ (H.toSubmodule.subtype.baseChange B u) := by
  obtain ⟨x, hx, hxf⟩ := t.exists_mem_rootSpace_lie_eq_coroot i
  have hlie (y : H) : ⁅(y : 𝔤), x⁆ = (rootSystem H).root i y • x := by
    simpa using lie_eq_smul_of_mem_rootSpace hx y
  have hx2 := b.mem_ofEigenspaceAd_twoWeylVector_flip_layer_two_of_mem_rootSpace
    (support_subset_posRoots _ b i.property) hx
  rw [← hxf]
  refine t.miura_add_smul_one_tmul_lie δ hx2 ?_ ?_ (H.baseChange_subtype_lie_one_tmul hlie u) hs
  · have h2 := (rootSystem H).root_coroot_two i
    rw [rootSystem_toLinearMap_apply] at h2
    rw [hxf, hlie, h2, ofNat_smul_eq_nsmul]
  · -- The linear map underlying `H.incl` is by definition the inclusion `H.toSubmodule.subtype`.
    exact baseChange_incl_mem_ofEigenspaceAd_twoWeylVector_flip_layer_zero b u

/-- **The first-order flow of the screening of a simple root.** In the situation of
`IsSl2Triple.miura_add_smul_one_tmul_coroot`, let `ε` be a horizontal element with `ε ^ 2 = 0` and
let `s` solve the linear equation `δ s = -α_i(u) s`. Then `u + ε s α_i^∨` and `u` have the same
Miura transform: the Miura transformation is invariant under the infinitesimal transformation
`u ↦ u + ε s α_i^∨`. -/
theorem miura_add_mul_smul_one_tmul_coroot (i : b.support) (u : B ⊗[K] H) {ε s : B}
    (hε : ε ^ 2 = 0) (hδε : δ ε = 0)
    (hs : δ s = -(((rootSystem H).root i).baseChange B u * s)) :
    t.miura δ (H.toSubmodule.subtype.baseChange B u +
        (ε * s) • 1 ⊗ₜ (((rootSystem H).coroot i : H) : 𝔤)) =
      t.miura δ (H.toSubmodule.subtype.baseChange B u) :=
  t.miura_add_smul_one_tmul_coroot δ i u (δ.riccati_mul_of_sq_eq_zero hε hδε
    (add_eq_zero_iff_eq_neg.2 hs))

end IsSl2Triple
