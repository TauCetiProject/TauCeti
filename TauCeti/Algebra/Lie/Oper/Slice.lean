/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Gauge.Pullback
public import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
public import TauCeti.RingTheory.Derivation.Schwarzian
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.Sl2.Centralizer
import TauCeti.Algebra.Ring.Invertible
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Derivation.Basic

/-!
# The pullback of oper normal forms along a change of coordinate

Let `(h, e, f)` be an `sl₂` triple in a Lie algebra `𝔤` over a field `K`, and suppose that `𝔤` is
the direct sum of the eigenspaces of `ad ρ`, for `ρ = h / 2`, at the integers. This forces `K` to
have characteristic zero. For the principal triple of a split semisimple Lie algebra the hypothesis
holds, with `ρ = ρ^∨`
(`TauCeti.isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast`). For the comparison
with normal forms `𝔤` is assumed to be finite-dimensional. Over a commutative differential
`K`-algebra `(B, δ)`, the connections `δ + f + q` with `q ∈ B ⊗ ker (ad e)` are the Drinfeld–Sokolov
normal forms (`IsSl2Triple.normalForm`); for the principal triple they are the canonical
representatives of opers of the adjoint group.

Let `σ : B → B'` satisfy the chain rule `δ' (σ b) = v σ(δ b)` for a unit `v`, as the substitution of
a change of coordinate `φ` does with `v = φ'`. This file computes the normal form of the rescaled
pullback `TauCeti.connectionPullback` of `δ + f + q`. It is `δ' + f + q^σ`, where

`q^σ = v v^ρ(σ(q)) - (1/2) {v} e`

and `{v} = δ' (δ' v / v) - (1/2) (δ' v / v)²` is the Schwarzian. Indeed the pullback is
`δ' + f + v v^ρ(σ(q)) - c ρ` with `c = δ' v / v`, and the gauge transformation by `exp ((c / 2) e)`
removes the term `c ρ` and adds `-(1/2) {v} e`
(`IsSl2Triple.expGauge_connectionPullback_one_tmul_f_add`).

If `p i` are eigenvectors of `ad ρ` with eigenvalues `d i`, then the coordinates of `∑ u i ⊗ p i`
transform by `u i ↦ σ(u i) v ^ (d i + 1)`, except that `(1/2) {v}` is subtracted from the coordinate
of `e` (`IsSl2Triple.operPullback_sum_tmul`). The composition law of the Schwarzian makes these
transformations compatible with composition (`IsSl2Triple.operPullback_operPullback`).

The case of Laurent series and formal coordinates is in `TauCeti.Algebra.Lie.Oper.Coordinate`.

## Main definitions

* `IsSl2Triple.operPullback hρ σ v δ'`: the map `q ↦ q^σ`.
* `IsSl2Triple.operLieDeriv δ a`: its first-order part along the derivation `a δ`.

## Main results

* `IsSl2Triple.normalForm_connectionPullback_one_tmul_f_add`: the normal form of the pullback of
  `δ + f + q` is `δ' + f + q^σ`.
* `IsSl2Triple.normalForm_connectionPullback`: more generally, if `δ + a` has the normal form
  `δ + f + q`, then its pullback has the normal form `δ' + f + q^σ`.
* `IsSl2Triple.expGauge_expGauge_connectionPullback`: the pullback of an arbitrary connection
  `δ + a`, with `a - f` of nonnegative weight, is carried to `δ' + f + q^σ` by two exponential gauge
  transformations, where `δ + f + q` is the normal form of `δ + a`.
* `IsSl2Triple.operPullback_operPullback` and `IsSl2Triple.map_operPullback`: the composition law
  and naturality.
* `IsSl2Triple.operPullback_sum_tmul`: the formula in homogeneous coordinates.
* `IsSl2Triple.operPullback_eq_add_smul_operLieDeriv`: the first-order part.
* `IsSl2Triple.operLieDeriv_eq_gradedLieDeriv_sub_add`: the infinitesimal pullback of a canonical
  representative `δ + f + w` is `L_a (f + w) - δ²(a) ρ`, for the graded Lie derivative `L_a`, plus
  an infinitesimal gauge transformation.
* `IsSl2Triple.baseChange_one_tmul_f_operLieDeriv`: for an invariant form `κ`, the coordinate
  `c = κ(f, q)` changes by `a δ(c) + 2 δ(a) c - (1/2) κ(f, e) δ³(a)`.
* `IsSl2Triple.operLieDeriv_commutator`: the infinitesimal pullbacks represent the derivations
  `a δ`.
* `IsSl2Triple.smul_gradedPullback_operLieDeriv`: the infinitesimal pullbacks are equivariant under
  pullbacks.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3, equation (4.2-3), and §4.2.4.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
-/

public section

open LieAlgebra TauCeti
open scoped TensorProduct

namespace IsSl2Triple

variable {K 𝔤 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] {h e f : 𝔤}

variable (t : IsSl2Triple h e f)
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))
  {B B' B'' : Type*} [CommRing B] [Algebra K B] [CommRing B'] [Algebra K B'] [CommRing B'']
  [Algebra K B'']

include t

/-- The graded pullback multiplies `1 ⊗ e` by `v`. -/
theorem gradedPullback_one_tmul_e (σ : B →ₐ[K] B') (v : B'ˣ) :
    gradedPullback hρ σ v (1 ⊗ₜ e) = (v : B') • 1 ⊗ₜ e := by
  have := t.charZero_of_isInternal_eigenspace_ad_inv_two_smul_intCast hρ
  simp [gradedPullback_tmul_of_mem hρ σ v t.e_mem_eigenspace_ad_inv_two_smul,
    TensorProduct.smul_tmul']

/-- The graded pullback divides `1 ⊗ f` by `v`. -/
theorem gradedPullback_one_tmul_f (σ : B →ₐ[K] B') (v : B'ˣ) :
    gradedPullback hρ σ v (1 ⊗ₜ f) = ((v⁻¹ : B'ˣ) : B') • 1 ⊗ₜ f := by
  have := t.charZero_of_isInternal_eigenspace_ad_inv_two_smul_intCast hρ
  simp [gradedPullback_tmul_of_mem hρ σ v t.f_mem_eigenspace_ad_inv_two_smul,
    TensorProduct.smul_tmul']

/-- The centralizer of `e` is stable under `ad (h / 2)`. -/
theorem lie_inv_two_smul_h_mem_ker_ad_e {x : 𝔤} (hx : x ∈ (ad K 𝔤 e).ker) :
    ⁅(2 : K)⁻¹ • h, x⁆ ∈ (ad K 𝔤 e).ker := by
  rw [ad_eq_toEnd] at hx ⊢
  rw [smul_lie]
  exact Submodule.smul_mem _ _ (t.lie_h_mem_ker_toEnd_e hx)

/-- The graded pullback preserves the centralizer of `e`. -/
theorem gradedPullback_mem_ker_ad_e (σ : B →ₐ[K] B') (v : B'ˣ) {q : B ⊗[K] 𝔤}
    (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    gradedPullback hρ σ v q ∈ (ad K 𝔤 e).ker.baseChange B' := by
  have := t.charZero_of_isInternal_eigenspace_ad_inv_two_smul_intCast hρ
  exact gradedPullback_mem_baseChange hρ σ v (fun x ↦ t.lie_inv_two_smul_h_mem_ker_ad_e) hq

/-! ### The pullback -/

variable [Invertible (2 : B')] [Invertible (2 : B'')]

omit t in
/-- **The pullback of a canonical representative.** This is `q ↦ v v^ρ(σ(q)) - (1/2) {v} e`, where
`ρ = h / 2` and `{v}` is the Schwarzian of `v` along `δ'`. If `σ` satisfies the chain rule
`δ' (σ b) = v σ(δ b)` and `q ∈ B ⊗ ker (ad e)`, then `δ' + f + q^σ` is the normal form of the
rescaled pullback of `δ + f + q`
(`IsSl2Triple.normalForm_connectionPullback_one_tmul_f_add`). -/
noncomputable def operPullback (_t : IsSl2Triple h e f) (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') (q : B ⊗[K] 𝔤) : B' ⊗[K] 𝔤 :=
  (v : B') • gradedPullback hρ σ v q - (⅟(2 : B') * δ'.schwarzian v) • 1 ⊗ₜ e

theorem operPullback_def (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') (q : B ⊗[K] 𝔤) : t.operPullback hρ σ v δ' q =
      (v : B') • gradedPullback hρ σ v q - (⅟(2 : B') * δ'.schwarzian v) • 1 ⊗ₜ e :=
  (rfl)

/-- The pullback of a canonical representative is a canonical representative. -/
theorem operPullback_mem_ker_ad_e (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') {q : B ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    t.operPullback hρ σ v δ' q ∈ (ad K 𝔤 e).ker.baseChange B' := by
  rw [operPullback_def]
  exact sub_mem (Submodule.smul_mem _ _ (t.gradedPullback_mem_ker_ad_e hρ σ v hq))
    (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 (by simp)))

/-- For `v = 1`, the case of a homomorphism of differential algebras, the pullback is the extension
of `σ`. -/
@[simp]
theorem operPullback_one_right (σ : B →ₐ[K] B') (δ' : Derivation K B' B') (q : B ⊗[K] 𝔤) :
    t.operPullback hρ σ 1 δ' q = ExtendScalars.map σ LieHom.id q := by
  simp [operPullback_def]

/-- **The composition law of the pullbacks**: if `τ : B' → B''` satisfies the chain rule for the
unit `w`, then pulling back along `(σ, v)` and then along `(τ, w)` is pulling back along
`(τ ∘ σ, τ(v) w)`. -/
theorem operPullback_operPullback {δ' : Derivation K B' B'} {δ'' : Derivation K B'' B''}
    (σ : B →ₐ[K] B') (v : B'ˣ) {τ : B' →ₐ[K] B''} {w : B''ˣ}
    (hτ : ∀ b, δ'' (τ b) = w * τ (δ' b)) (q : B ⊗[K] 𝔤) :
    t.operPullback hρ τ w δ'' (t.operPullback hρ σ v δ' q) =
      t.operPullback hρ (τ.comp σ) (Units.map (τ : B' →* B'') v * w) δ'' q := by
  have hS : δ''.schwarzian (Units.map (τ : B' →* B'') v * w) =
      (w : B'') ^ 2 * τ (δ'.schwarzian v) + δ''.schwarzian w := by
    simpa only [AlgHom.toRingHom_toMonoidHom, RingHom.coe_coe] using
      δ'.schwarzian_map_mul δ'' (σ := (τ : B' →+* B''))
        (by simpa only [RingHom.coe_coe] using hτ) v
  simp only [operPullback_def, map_sub, gradedPullback_smul, gradedPullback_gradedPullback,
    t.gradedPullback_one_tmul_e, hS, map_mul, map_invOf_ofNat, Units.val_mul, Units.coe_map,
    MonoidHom.coe_ofClass]
  module

omit [Invertible (2 : B'')] in
/-- **Naturality of the pullback in the coefficients.** Let `g : B → C` and `g' : B' → C'` be
homomorphisms with `g' ∘ σ = τ ∘ g`, and let `g'` commute with the derivations. Then `g'` carries
the pullback along `(σ, v)` to the pullback along `(τ, g'(v))`. -/
theorem map_operPullback {C C' : Type*} [CommRing C] [Algebra K C] [CommRing C'] [Algebra K C']
    [Invertible (2 : C')] {σ : B →ₐ[K] B'} {τ : C →ₐ[K] C'} {g : B →ₐ[K] C} {g' : B' →ₐ[K] C'}
    (hg : g'.comp σ = τ.comp g) (v : B'ˣ) {δ' : Derivation K B' B'} {ε : Derivation K C' C'}
    (hg' : ∀ b, ε (g' b) = g' (δ' b)) (q : B ⊗[K] 𝔤) :
    ExtendScalars.map g' LieHom.id (t.operPullback hρ σ v δ' q) =
      t.operPullback hρ τ (Units.map (g' : B' →* C') v) ε (ExtendScalars.map g LieHom.id q) := by
  have hS : g' (δ'.schwarzian v) = ε.schwarzian (Units.map (g' : B' →* C') v) := by
    simpa only [AlgHom.toRingHom_toMonoidHom, RingHom.coe_coe] using
      δ'.map_schwarzian ε (σ := (g' : B' →+* C')) (fun b ↦ by simp only [RingHom.coe_coe, hg']) v
  simp only [operPullback_def, map_sub, ExtendScalars.map_smulₛₗ, map_gradedPullback hρ hg,
    ExtendScalars.map_apply_tmul, map_mul, map_invOf_ofNat, hS, map_one, LieHom.id_apply,
    Units.coe_map, MonoidHom.coe_ofClass]

omit [Invertible (2 : B')] in
/-- The rescaled pullback of the connection `δ + f + q`, before it is brought to its normal form.
The coefficient of `f` is again `1`. -/
theorem connectionPullback_one_tmul_f_add (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') (q : B ⊗[K] 𝔤) :
    connectionPullback hρ σ v δ' (1 ⊗ₜ f + q) =
      1 ⊗ₜ f + (v : B') • gradedPullback hρ σ v q -
        δ'.logDeriv (.ofMul v) • 1 ⊗ₜ ((2 : K)⁻¹ • h) := by
  rw [connectionPullback_def, map_add, t.gradedPullback_one_tmul_f, smul_add, smul_smul,
    Units.mul_inv, one_smul]

omit [Invertible (2 : B')] in
/-- The rescaled pullback preserves the connections `δ + a` with `a - f` of nonnegative weight. -/
theorem connectionPullback_sub_mem_layer_zero (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    connectionPullback hρ σ v δ' a - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B' := by
  have hh : (2 : K)⁻¹ • h ∈ (LieFiltration.ofEigenspaceAd K h).layer 0 :=
    Submodule.smul_mem _ _
      (LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero h (by simp))
  rw [← add_sub_cancel (1 ⊗ₜ f) a, t.connectionPullback_one_tmul_f_add, add_sub_assoc,
    add_sub_cancel_left]
  exact sub_mem (Submodule.smul_mem _ _ (gradedPullback_mem_baseChange_layer hρ σ v ha))
    (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 hh))

section Gauge

variable [CharZero K] [FiniteDimensional K 𝔤]

/-- **The gauge transformation of the pullback of a canonical representative.** For
`q ∈ B ⊗ ker (ad e)` and `c = δ' v / v`, the exponential of `(c / 2) e` carries the rescaled
pullback `δ' + f + v v^ρ(σ(q)) - c ρ` of `δ + f + q` to `δ' + f + q^σ`. -/
theorem expGauge_connectionPullback_one_tmul_f_add (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') {q : B ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    (Lie.Derivation.ofDerivation 𝔤 δ').expGauge
        ((⅟(2 : B') * δ'.logDeriv (.ofMul v)) • 1 ⊗ₜ e)
        (connectionPullback hρ σ v δ' (1 ⊗ₜ f + q)) =
      1 ⊗ₜ f + t.operPullback hρ σ v δ' q := by
  have hmem := Submodule.smul_mem _ (v : B') (t.gradedPullback_mem_ker_ad_e hρ σ v hq)
  have hhalf : δ'.logDeriv (.ofMul v) • (1 : B') ⊗ₜ[K] ((2 : K)⁻¹ • h) =
      (⅟(2 : B') * δ'.logDeriv (.ofMul v)) • 1 ⊗ₜ h := by
    rw [TensorProduct.tmul_inv_ofNat_smul, smul_smul, mul_comm]
  rw [t.connectionPullback_one_tmul_f_add, hhalf, t.expGauge_smul_one_tmul_e δ' _ hmem,
    operPullback_def, Derivation.schwarzian_def, Derivation.leibniz, Derivation.map_invOf_ofNat,
    smul_zero, add_zero, smul_eq_mul]
  module

/-- **The normal form of the pullback of a canonical representative.** For `q ∈ B ⊗ ker (ad e)`, the
rescaled pullback of `δ + f + q` has the Drinfeld–Sokolov normal form `δ' + f + q^σ`. -/
theorem normalForm_connectionPullback_one_tmul_f_add (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') {q : B ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    t.normalForm δ' (connectionPullback hρ σ v δ' (1 ⊗ₜ f + q)) =
      1 ⊗ₜ f + t.operPullback hρ σ v δ' q := by
  have h := t.expGauge_connectionPullback_one_tmul_f_add hρ σ v δ' hq
  rw [normalForm_def, ← t.eq_normalFormGauge δ' (Submodule.smul_mem _ _
    (Submodule.tmul_mem_baseChange_of_mem 1 t.e_mem_ofEigenspaceAd_layer_two)) ?_, h]
  rw [h, add_sub_cancel_left]
  exact t.operPullback_mem_ker_ad_e hρ σ v δ' hq

/-- **The pullback of an arbitrary connection.** Let `σ` satisfy the chain rule
`δ' (σ b) = v σ(δ b)`, and let `δ + f + q` be the normal form of `δ + a`, where `a - f` has
nonnegative weight. The rescaled pullback of `δ + a` is carried to `δ' + f + q^σ` by two successive
gauge transformations: the exponential of the graded pullback of the gauge element of `a`, and then
that of `(c / 2) e`, with `c = δ' v / v`. -/
theorem expGauge_expGauge_connectionPullback {σ : B →ₐ[K] B'} {v : B'ˣ}
    {δ : Derivation K B B} {δ' : Derivation K B' B'} (hσ : ∀ b, δ' (σ b) = v * σ (δ b))
    {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    (Lie.Derivation.ofDerivation 𝔤 δ').expGauge
        ((⅟(2 : B') * δ'.logDeriv (.ofMul v)) • 1 ⊗ₜ e)
        ((Lie.Derivation.ofDerivation 𝔤 δ').expGauge
          (gradedPullback hρ σ v (t.normalFormGauge δ a)) (connectionPullback hρ σ v δ' a)) =
      1 ⊗ₜ f + t.operPullback hρ σ v δ' (t.normalForm δ a - 1 ⊗ₜ f) := by
  rw [← connectionPullback_expGauge hρ hσ (t.isNilpotent_ad_of_mem_baseChange_layer two_pos
    (t.normalFormGauge_mem_layer_two δ a)), ← normalForm_def,
    ← t.expGauge_connectionPullback_one_tmul_f_add hρ σ v δ' (t.normalForm_sub_mem_ker_ad_e δ ha),
    add_sub_cancel]

/-- **The normal form of the pullback of an arbitrary connection.** Let `σ` satisfy the chain rule
`δ' (σ b) = v σ(δ b)`, and let `δ + f + q` be the normal form of `δ + a`, where `a - f` has
nonnegative weight. Then `δ' + f + q^σ` is the normal form of the rescaled pullback of `δ + a`. -/
theorem normalForm_connectionPullback {σ : B →ₐ[K] B'} {v : B'ˣ}
    {δ : Derivation K B B} {δ' : Derivation K B' B'} (hσ : ∀ b, δ' (σ b) = v * σ (δ b))
    {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    t.normalForm δ' (connectionPullback hρ σ v δ' a) =
      1 ⊗ₜ f + t.operPullback hρ σ v δ' (t.normalForm δ a - 1 ⊗ₜ f) := by
  have hx := t.normalFormGauge_mem_layer_two δ a
  rw [← t.normalForm_connectionPullback_one_tmul_f_add hρ σ v δ'
      (t.normalForm_sub_mem_ker_ad_e δ ha), add_sub_cancel, normalForm_def t δ,
    connectionPullback_expGauge hρ hσ (t.isNilpotent_ad_of_mem_baseChange_layer two_pos hx),
    t.normalForm_expGauge δ' (t.connectionPullback_sub_mem_layer_zero hρ σ v δ' ha)
      (gradedPullback_mem_baseChange_layer hρ σ v hx)]

end Gauge

/-- **The pullback in homogeneous coordinates.** Let `p i` be eigenvectors of `ad (h / 2)` with
eigenvalues `d i`. The coordinate `u i` of `p i` is carried to `σ(u i) v ^ (d i + 1)`, and
`(1/2) {v}` is subtracted from the coordinate of `e`. -/
theorem operPullback_sum_tmul (σ : B →ₐ[K] B') (v : B'ˣ) (δ' : Derivation K B' B') {ι : Type*}
    (s : Finset ι) {d : ι → ℤ} {p : ι → 𝔤}
    (hp : ∀ i ∈ s, p i ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d i : K)) (u : ι → B) :
    t.operPullback hρ σ v δ' (∑ i ∈ s, u i ⊗ₜ p i) =
      ∑ i ∈ s, (σ (u i) * ((v ^ (d i + 1) : B'ˣ) : B')) ⊗ₜ p i -
        (⅟(2 : B') * δ'.schwarzian v) • 1 ⊗ₜ e := by
  rw [operPullback_def, map_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [gradedPullback_tmul_of_mem hρ σ v (hp i hi), TensorProduct.smul_tmul', smul_eq_mul,
    zpow_add_one, Units.val_mul]
  congr 1
  ring

/-! ### The infinitesimal pullback -/

section Deriv

variable [Invertible (2 : B)] (δ : Derivation K B B)

/-- **The infinitesimal pullback of a canonical representative**, along the derivation `a δ` for
`a ∈ B`: `q ↦ a δ(q) + δ(a) (q + [ρ, q]) - (1/2) δ³(a) e`, where `ρ = h / 2`. It is the first-order
part of `IsSl2Triple.operPullback` (`IsSl2Triple.operPullback_eq_add_smul_operLieDeriv`). -/
noncomputable def operLieDeriv (_t : IsSl2Triple h e f) (a : B) (q : B ⊗[K] 𝔤) : B ⊗[K] 𝔤 :=
  gradedLieDeriv ((2 : K)⁻¹ • h) δ a q - (⅟(2 : B) * δ (δ (δ a))) • 1 ⊗ₜ e

theorem operLieDeriv_def (a : B) (q : B ⊗[K] 𝔤) : t.operLieDeriv δ a q =
    gradedLieDeriv ((2 : K)⁻¹ • h) δ a q - (⅟(2 : B) * δ (δ (δ a))) • 1 ⊗ₜ e :=
  (rfl)

/-- **The infinitesimal pullback up to a gauge transformation.** For `w ∈ B ⊗ ker (ad e)`, the
infinitesimal pullback of `w` is `L_a (f + w) - δ²(a) ρ`, where `L_a` is the graded Lie derivative
`TauCeti.gradedLieDeriv` along `a δ` and `ρ = h / 2`, plus the covariant derivative
`δ x + [f + w, x]` of `x = -(1/2) δ²(a) e`. The covariant derivative of `x` is the variation of the
connection under the infinitesimal gauge transformation by `-x`. -/
theorem operLieDeriv_eq_gradedLieDeriv_sub_add (a : B) {w : B ⊗[K] 𝔤}
    (hw : w ∈ (ad K 𝔤 e).ker.baseChange B) :
    t.operLieDeriv δ a w =
      gradedLieDeriv ((2 : K)⁻¹ • h) δ a (1 ⊗ₜ f + w) - δ (δ a) • 1 ⊗ₜ ((2 : K)⁻¹ • h) +
        (Lie.Derivation.ofDerivation 𝔤 δ (-(⅟(2 : B) * δ (δ a)) • 1 ⊗ₜ e) +
          ⁅1 ⊗ₜ f + w, -(⅟(2 : B) * δ (δ a)) • (1 : B) ⊗ₜ[K] e⁆) := by
  obtain hB | hB := subsingleton_or_nontrivial B
  · exact Subsingleton.elim (h := Module.subsingleton B _) _ _
  have : NeZero (2 : K) := ⟨fun h2 ↦ Invertible.ne_zero (2 : B) (two_eq_zero_of_algebra h2)⟩
  have hwe : ⁅w, (1 : B) ⊗ₜ[K] e⁆ = 0 := by
    rw [← lie_skew, neg_eq_zero]
    exact ExtendScalars.mem_baseChange_ker_toEnd_iff.1 (by rwa [← ad_eq_toEnd])
  have h0 : Lie.Derivation.ofDerivation 𝔤 δ ((1 : B) ⊗ₜ[K] e) = 0 := by simp
  have hfe : ⁅(1 : B) ⊗ₜ[K] f, (1 : B) ⊗ₜ[K] e⁆ = -(2 : B) • 1 ⊗ₜ ((2 : K)⁻¹ • h) := by
    rw [ExtendScalars.bracket_tmul, t.symm.lie_e_f, TensorProduct.tmul_inv_ofNat_smul]
    simp [TensorProduct.tmul_neg]
  have hs : -(⅟2 * δ (δ a)) * -2 = δ (δ a) := by
    linear_combination δ (δ a) * invOf_mul_self (2 : B)
  -- The two parts of the covariant derivative of `x = -(1/2) δ²(a) e`.
  have hδx : Lie.Derivation.ofDerivation 𝔤 δ (-(⅟(2 : B) * δ (δ a)) • (1 : B) ⊗ₜ[K] e) =
      -((⅟(2 : B) * δ (δ (δ a))) • (1 : B) ⊗ₜ[K] e) := by
    simp only [neg_smul, map_neg, Lie.Derivation.ofDerivation_leibniz, h0, Derivation.leibniz,
      Derivation.map_invOf_ofNat, smul_zero, mul_zero, zero_add, add_zero, smul_eq_mul]
  have hlie : ⁅1 ⊗ₜ f + w, -(⅟(2 : B) * δ (δ a)) • (1 : B) ⊗ₜ[K] e⁆ =
      δ (δ a) • (1 : B) ⊗ₜ[K] ((2 : K)⁻¹ • h) := by
    simp only [lie_smul, add_lie, hwe, hfe, add_zero, smul_smul, hs]
  rw [operLieDeriv_def, gradedLieDeriv_one_tmul_add_of_mem t.f_mem_eigenspace_ad_inv_two_smul, hδx,
    hlie]
  abel

/-- **The infinitesimal pullback in the coordinate `κ(f, ·)`**: for an invariant form `κ` and
`c = κ(f, q)`, it is `c ↦ a δ(c) + 2 δ(a) c - (1/2) κ(f, e) δ³(a)`. -/
theorem baseChange_one_tmul_f_operLieDeriv {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤)
    (a : B) (q : B ⊗[K] 𝔤) :
    κ.baseChange B (1 ⊗ₜ f) (t.operLieDeriv δ a q) =
      a * δ (κ.baseChange B (1 ⊗ₜ f) q) + 2 * (δ a * κ.baseChange B (1 ⊗ₜ f) q) -
        κ f e • (⅟(2 : B) * δ (δ (δ a))) := by
  obtain hB | hB := subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  have : NeZero (2 : K) := ⟨fun h2 ↦ Invertible.ne_zero (2 : B) (two_eq_zero_of_algebra h2)⟩
  rw [operLieDeriv_def, map_sub, map_smul, LinearMap.BilinForm.baseChange_tmul,
    hκ.baseChange_one_tmul_gradedLieDeriv t.f_mem_eigenspace_ad_inv_two_smul]
  norm_num [Algebra.smul_def, mul_comm]

/-- The infinitesimal pullback preserves the canonical representatives. -/
theorem operLieDeriv_mem_ker_ad_e (a : B) {q : B ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    t.operLieDeriv δ a q ∈ (ad K 𝔤 e).ker.baseChange B := by
  rw [operLieDeriv_def]
  exact sub_mem (gradedLieDeriv_mem_baseChange (fun x ↦ t.lie_inv_two_smul_h_mem_ker_ad_e) δ a hq)
    (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 (by simp)))

/-- **The infinitesimal pullbacks represent the derivations `a δ`.** The affine maps `δ_a`, with
linear parts `L_a q = a δ(q) + δ(a) (q + [ρ, q])` (`TauCeti.gradedLieDeriv`), satisfy
`L_a (δ_b q) - L_b (δ_a q) = δ_(a δ(b) - b δ(a)) q`: the term `-(1/2) δ³(a) e` is a cocycle. -/
theorem operLieDeriv_commutator (a b : B) (q : B ⊗[K] 𝔤) :
    gradedLieDeriv ((2 : K)⁻¹ • h) δ a (t.operLieDeriv δ b q) -
        gradedLieDeriv ((2 : K)⁻¹ • h) δ b (t.operLieDeriv δ a q) =
      t.operLieDeriv δ (a * δ b - b * δ a) q := by
  have he : ⁅(1 : B) ⊗ₜ[K] ((2 : K)⁻¹ • h), (1 : B) ⊗ₜ[K] e⁆ = 1 ⊗ₜ e := by
    rw [ExtendScalars.bracket_tmul, one_mul, smul_lie, t.lie_h_e_nsmul,
      TensorProduct.tmul_inv_ofNat_smul, two_nsmul, TensorProduct.tmul_add, ← two_smul B,
      invOf_smul_smul]
  have hconst : Lie.Derivation.ofDerivation 𝔤 δ ((1 : B) ⊗ₜ[K] e) = 0 := by simp
  rw [operLieDeriv_def, operLieDeriv_def, operLieDeriv_def, map_sub, map_sub, sub_sub_sub_comm,
    gradedLieDeriv_commutator]
  simp only [gradedLieDeriv_apply, Lie.Derivation.ofDerivation_leibniz, lie_smul, he, hconst,
    Derivation.leibniz, Derivation.map_invOf_ofNat, map_sub, map_add, smul_eq_mul]
  module

/-- **The infinitesimal pullback in homogeneous coordinates.** The coordinate `u i` of an
eigenvector `p i` of `ad (h / 2)` with eigenvalue `d i` is carried to
`a δ(u i) + (d i + 1) δ(a) (u i)`, and `(1/2) δ³(a)` is subtracted from the coordinate of `e`. -/
theorem operLieDeriv_sum_tmul (a : B) {ι : Type*} (s : Finset ι) {d : ι → ℤ} {p : ι → 𝔤}
    (hp : ∀ i ∈ s, p i ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d i : K)) (u : ι → B) :
    t.operLieDeriv δ a (∑ i ∈ s, u i ⊗ₜ p i) =
      ∑ i ∈ s, (a * δ (u i) + ((d i + 1 : ℤ) : B) * (δ a * u i)) ⊗ₜ p i -
        (⅟(2 : B) * δ (δ (δ a))) • 1 ⊗ₜ e := by
  rw [operLieDeriv_def, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ gradedLieDeriv_tmul_of_mem (hp i hi) δ a (u i)

/-- **The first-order part of the pullback.** Let `ε ∈ B` be a constant with `ε² = 0`. The pullback
along `σ b = b + ε a δ(b)` and `v = 1 + ε δ(a)` is `q ↦ q + ε δ_a q`, where `δ_a` is
`IsSl2Triple.operLieDeriv`. -/
theorem operPullback_eq_add_smul_operLieDeriv {δ : Derivation K B B} {σ : B →ₐ[K] B} {v : Bˣ}
    {ε a : B} (hε : ε ^ 2 = 0) (hδ : δ ε = 0) (hσ : ∀ b, σ b = b + ε * (a * δ b))
    (hv : (v : B) = 1 + ε * δ a) (q : B ⊗[K] 𝔤) :
    t.operPullback hρ σ v δ q = q + ε • t.operLieDeriv δ a q := by
  rw [operPullback_def, operLieDeriv_def, δ.schwarzian_of_val_eq_one_add hε hδ hv, smul_sub,
    ← add_sub_assoc, smul_smul, mul_left_comm,
    smul_gradedPullback_eq_add_smul_gradedLieDeriv hρ hε hσ hv]

/-- **The infinitesimal pullbacks are equivariant.** Let `σ` satisfy the chain rule
`δ' (σ b) = v σ(δ b)`, so that the vector field `a δ` pulls back to `v⁻¹ σ(a) δ'`. Then the linear
part `q ↦ v v^ρ(σ(q))` of the pullback `q ↦ q^σ` carries the infinitesimal pullback `δ_a q` along
`a δ` to the infinitesimal pullback of `q^σ` along `v⁻¹ σ(a) δ'`. -/
theorem smul_gradedPullback_operLieDeriv {δ : Derivation K B B} {δ' : Derivation K B' B'}
    {σ : B →ₐ[K] B'} {v : B'ˣ} (hσ : ∀ b, δ' (σ b) = v * σ (δ b)) (a : B) (q : B ⊗[K] 𝔤) :
    (v : B') • gradedPullback hρ σ v (t.operLieDeriv δ a q) =
      t.operLieDeriv δ' (↑v⁻¹ * σ a) (t.operPullback hρ σ v δ' q) := by
  have h2 (c : B') : gradedLieDeriv ((2 : K)⁻¹ • h) δ' (↑v⁻¹ * σ a) (c • (1 : B') ⊗ₜ[K] e) =
      (↑v⁻¹ * σ a * δ' c + 2 * (δ' (↑v⁻¹ * σ a) * c)) • 1 ⊗ₜ e := by
    have := t.charZero_of_isInternal_eigenspace_ad_inv_two_smul_intCast hρ
    have he := gradedLieDeriv_tmul_of_mem (j := 1) t.e_mem_eigenspace_ad_inv_two_smul δ'
      (↑v⁻¹ * σ a) c
    simpa [TensorProduct.smul_tmul', one_add_one_eq_two] using he
  -- The transformation of `δ³ a` cancels the Lie derivative of the Schwarzian term of `q^σ`.
  have hS := δ.sq_mul_map_iterate_three δ' hσ a
  rw [operLieDeriv_def, operLieDeriv_def, operPullback_def, map_sub, map_sub, smul_sub,
    smul_gradedPullback_gradedLieDeriv hρ hσ, h2, gradedPullback_smul,
    t.gradedPullback_one_tmul_e hρ]
  generalize ↑v⁻¹ * σ a = a' at *
  simp only [map_mul, TauCeti.map_invOf_ofNat, Derivation.leibniz, smul_smul, sub_sub, ← add_smul,
    smul_eq_mul, Derivation.map_invOf_ofNat, mul_zero, add_zero]
  congr 2
  linear_combination ⅟(2 : B') * hS

end Deriv

end IsSl2Triple
