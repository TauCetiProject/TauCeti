/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.Cotangent.Basic
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# The bracket of continuous differentials on opers and the isomonodromy algebroid

Let `𝔤` be a split semisimple Lie algebra over a field `K` of characteristic zero, let `κ` be a
nondegenerate invariant symmetric form, and let `p` be a basis of `ker (ad e)` for a principal `sl₂`
triple `(2ρ^∨, e, f)`. The continuous differentials on the space of the opers
`d + (f + ∑ j, q_j(t) ⊗ p_j) dt` form a Lie–Rinehart algebra for the Drinfeld–Sokolov bracket. At an
oper `q`, `TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber` maps them onto the fibre
`ker (∇ : 𝔤((t)) / 𝔫((t)) → 𝔤((t)) / 𝔟((t)))` of the isomonodromy algebroid, where
`∇ x = x' + [A, x]`, and intertwines the anchors. This file shows that the map intertwines the
brackets.

A section of the isomonodromy algebroid is a family of classes of currents `x(q)`. The anchor sends
it to the vector field `r = -∇ x`, for representatives tangent to the space of normal forms. The
bracket of two sections `x` and `y` with the vector fields `r` and `s` is

`-[x, y] + ∂_r y - ∂_s x`,

where the derivatives take into account that the sections vary with the oper. The minus sign is
the one of the gauge action: the vector field of the constant label `x` is the infinitesimal *left*
gauge action, and `x ↦ -∇ x` reverses the sign of the bracket of currents. The main theorem
`TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_completedKoszulBracket` says that the image of
`[ξ, η]` is this class if `x` and `y` represent the images of `ξ` and `η`. The derivatives `∂_r y`
and `∂_s x` are first-order variations of the representatives, along which they still represent `η`
and `ξ`. The result does not depend on their choice.

The formula is proved at the opers with coefficients in `K`. A function on the opers is determined
by its values there (`TauCeti.LaurentCoordinateAlgebra.ext_of_forall_eval_eq`), and hence so is a
continuous differential.

**Proof.** On the space of all connections, the gradient current of `{U, V}` is
`[X, Y] + ∂_(∇ X) Y - ∂_(∇ Y) X` for the gradient currents `X` and `Y` of `U` and `V`
(`TauCeti.CurrentAlgebra.differentialCurrent_completedKoszulBracket`). Let `U` and `V` be invariant
extensions of functions `u` and `v` on the opers. Then `X = x + n` and `Y = y + m`, where `∇ x` and
`∇ y` have values in `ker (ad e)` and `n` and `m` have values in `𝔫`. The bracket `{V, H_n}` with
the linear function `H_n` vanishes on the slice, since `V` is invariant, and its gradient current is
`[Y, n] - ∂_(∇ n) Y`. So the terms with `n` and `m` cancel in the pairings with `ker (ad e)`, except
for `[n, m]`, which is orthogonal to `ker (ad e)`. This proves the formula for `ξ = du` and
`η = dv`. For the general case, the residue pairings of `[x, y]` are residue pairings with the
values of `ξ` and of `η`, so the criterion
`TauCeti.PoissonBracket.coeff_valueAt_completedKoszulBracket` applies.

## Main results

* `TauCeti.CurrentAlgebra.eq_of_adConnection_mem_of_forall_baseChange_apply_eq`: a current `x` with
  `∇ x` in `ker (ad e)((t))` is determined by its pairings with `ker (ad e)`.
* `TauCeti.CurrentAlgebra.gradient_drinfeldSokolovOperPoisson`: the gradient of the
  Drinfeld–Sokolov bracket of two functions.
* `TauCeti.CurrentAlgebra.valueAt_completedKoszulBracket_drinfeldSokolovOperPoisson`: the value at
  an oper of the bracket of two continuous differentials.
* `TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_completedKoszulBracket`: the map to the
  algebroid fibre intertwines the brackets, for variable sections.
* `TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_completedKoszulBracket_of_adConnection_eq_zero`:
  on the stabilizers of an oper the bracket is minus the bracket of currents.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2–4.4, for the
  isomorphism of the algebroid of differentials on the opers with the isomonodromy algebroid.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036, for the bracket in terms of gradients.
-/

public section

noncomputable section

open Module TrivSqZeroExt
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra _root_.LieAlgebra _root_.LieAlgebra.IsKilling

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-! ### Currents with covariant derivative in the centralizer -/

variable {ι ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm)
  (c : Basis ι K 𝔤) (hκb : Function.Bijective κ) {e f : 𝔤} [Fintype ν]
  (p : Basis ν K (ad K 𝔤 e).ker) {q : ν → K⸨X⸩} (hq : ∃ N, IsPoleBound q N)

/-- The oper with coordinates `q`, in its Drinfeld–Sokolov normal form. -/
local notation "A_q" => sliceConnection f (fun j ↦ (p j : 𝔤)) q

/-- The adjoint connection `x ↦ x' + [A, x]` of the oper with coordinates `q`. -/
local notation "∇" => LieDerivation.adConnection (vectorFieldDerivation K 𝔤 1) A_q

section Sl2Triple

variable {h : 𝔤} (t : IsSl2Triple h e f)

include hκ t in
/-- The residue pairing of a current `z` with the currents `x` for which `∇ x` has values in the
centralizer of `e` is a combination of the pairings `κ(x, p j)`. The form `κ` need not be symmetric
or nondegenerate. -/
theorem exists_forall_residueProductPairing_eq_sum (z : currentAlgebra K 𝔤) :
    ∃ u : ν → K⸨X⸩, ∀ x, ∇ x ∈ (ad K 𝔤 e).ker.baseChange K⸨X⸩ →
      residueProductPairing K 𝔤 κ x z = ∑ j, LaurentSeries.residueProductPairing K
        (κ.baseChange K⸨X⸩ x (1 ⊗ₜ (p j : 𝔤))) (u j) := by
  obtain ⟨M, -, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  -- modify `z` by a covariant derivative `∇ w`, with `w` in the range of `ad e`
  obtain ⟨w, hw, hzw⟩ := t.exists_mem_range_ad_e_add_adConnection_mem_ker_ad_e
    (relativeLaurentSeriesDerivation K K)
    (t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q) (i := M) (y := z)
    (by rw [hM, Submodule.baseChange_top]; exact Submodule.mem_top)
  rw [← vectorFieldDerivation_one] at hzw
  obtain ⟨u, hu, -⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p hzw
  refine ⟨u, fun x hx ↦ ?_⟩
  obtain ⟨v, hv, -⟩ := Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p hx
  -- the centralizer of `e` is orthogonal to the range of `ad e`
  have hpw (j : ν) : κ.baseChange K⸨X⸩ (1 ⊗ₜ (p j : 𝔤)) w = 0 := by
    have hle : (ad K 𝔤 e).range.baseChange K⸨X⸩ ≤
        LinearMap.ker (κ.baseChange K⸨X⸩ (1 ⊗ₜ (p j : 𝔤))) := by
      refine Submodule.baseChange_le_iff_le_comap.2 ?_
      rintro _ ⟨a, rfl⟩
      have hp : ⁅(p j : 𝔤), e⁆ = 0 := by
        rw [← lie_skew, neg_eq_zero]
        exact (p j).property
      have h : κ (p j) ⁅e, a⁆ = 0 := by
        rw [← hκ.apply_lie_assoc, hp, map_zero, LinearMap.zero_apply]
      simp [LinearMap.BilinForm.baseChange_tmul, h]
    exact hle (Submodule.baseChange_mono _ inf_le_right hw)
  have h : residueProductPairing K 𝔤 κ x (∇ w) = 0 := by
    rw [← neg_eq_zero, ← residueProductPairing_adConnection_left hκ, hv, map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [residueProductPairing_apply_eq_coeff_baseChange, TensorProduct.tmul_eq_smul_one_tmul,
      map_smul, LinearMap.smul_apply, hpw, smul_zero, HahnSeries.coeff_zero]
  rw [← add_zero (residueProductPairing K 𝔤 κ x z), ← h, ← map_add, hu, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ residueProductPairing_tmul_right ..

omit [FiniteDimensional K 𝔤] in
include hκ hκb t in
/-- A current `x` for which `∇ x` has values in the centralizer of `e` is determined by the pairings
`κ(x, p j)`. -/
theorem eq_of_adConnection_mem_of_forall_baseChange_apply_eq {x x' : currentAlgebra K 𝔤}
    (hx : ∇ x ∈ (ad K 𝔤 e).ker.baseChange K⸨X⸩) (hx' : ∇ x' ∈ (ad K 𝔤 e).ker.baseChange K⸨X⸩)
    (h : ∀ j, κ.baseChange K⸨X⸩ x (1 ⊗ₜ (p j : 𝔤)) = κ.baseChange K⸨X⸩ x' (1 ⊗ₜ (p j : 𝔤))) :
    x = x' := by
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  refine CurrentAlgebra.ext K 𝔤 fun n ↦ hκb.injective (LinearMap.ext fun z ↦ ?_)
  obtain ⟨u, hu⟩ := exists_forall_residueProductPairing_eq_sum hκ p t (q := q)
    (HahnSeries.single (-1 - n) 1 ⊗ₜ z)
  have hres : residueProductPairing K 𝔤 κ x (HahnSeries.single (-1 - n) 1 ⊗ₜ z) =
      residueProductPairing K 𝔤 κ x' (HahnSeries.single (-1 - n) 1 ⊗ₜ z) := by
    simp only [hu x hx, hu x' hx', h]
  simpa [residueProductPairing_single_tmul_right] using hres

/-- For fixed currents `w` and `z`, let `x` represent the image of `ξ` in the algebroid fibre, with
`∇ x` in the centralizer of `e`. The residue pairing of `[x, w]` with `z` is a residue pairing with
the value of `ξ`. -/
private theorem exists_forall_residueProductPairing_lie_eq_sum (w z : currentAlgebra K 𝔤) :
    ∃ u : ν → K⸨X⸩, ∀ (ξ : CompletedDifferential ν K) (x : currentAlgebra K 𝔤),
      ∇ x ∈ (ad K 𝔤 e).ker.baseChange K⸨X⸩ →
      (cotangentToAlgebroidFiber hκ hκb p hq t ξ).val = Submodule.Quotient.mk x →
      residueProductPairing K 𝔤 κ ⁅x, w⁆ z = ∑ j, LaurentSeries.residueProductPairing K
        (CompletedDifferential.valueAt q hq ξ j) (u j) := by
  obtain ⟨u, hu⟩ := exists_forall_residueProductPairing_eq_sum hκ p t (q := q) ⁅w, z⁆
  refine ⟨-u, fun ξ x hx hxξ ↦ ?_⟩
  rw [(lieInvariant_residueProductPairing K 𝔤 hκ).apply_lie_assoc, hu x hx]
  simp [baseChange_apply_eq_neg_valueAt_of_cotangentToAlgebroidFiber_eq_mk hκ hκb p hq t hxξ]

end Sl2Triple

/-! ### The bracket -/

variable [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base}

/-- The currents with values in the Borel subalgebra. -/
local notation "𝔟ₜ" => Submodule.baseChange K⸨X⸩ (LieFiltration.layer
  (LieFiltration.ofEigenspaceAd K
    (Subtype.val (twoWeylVector (RootPairing.flip (rootSystem H)) (RootPairing.Base.flip b)))) 0)

/-- The currents with values in the positive nilradical. -/
local notation "𝔫ₜ" => Submodule.baseChange K⸨X⸩ (LieFiltration.layer
  (LieFiltration.ofEigenspaceAd K
    (Subtype.val (twoWeylVector (RootPairing.flip (rootSystem H)) (RootPairing.Base.flip b)))) 2)

variable (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)

section Gradient

variable [Fintype ι] [DecidableEq ι]

/-- **The infinitesimal equivariance of gradient currents**: at a connection of a slice in the
direction of elements `a j` of the Borel subalgebra, and along the gauge transformation by a current
`n` with values in `𝔫`, the gradient current `X` of a function which is invariant on the level set
changes by `[X, n]`, up to a current which is orthogonal to the `a j`. -/
theorem baseChange_differentialCurrentDeriv_adConnection_of_mem_normalizer
    {a : ν → 𝔤} (ha : ∀ j, a j ∈ (LieFiltration.ofEigenspaceAd K
      ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)).layer 0) (q : ν → K⸨X⸩)
    {g : LaurentCoordinateAlgebra ι K} (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)))
    {n : currentAlgebra K 𝔤} (hn : n ∈ 𝔫ₜ) (j : ν) :
    κ.baseChange K⸨X⸩ (1 ⊗ₜ a j) (differentialCurrentDeriv c κ (sliceConnection f a q)
        ((vectorFieldDerivation K 𝔤 1).adConnection (sliceConnection f a q) n) (d ι K g)) =
      κ.baseChange K⸨X⸩ (1 ⊗ₜ a j) ⁅gradientCurrent c κ (sliceConnection f a q) g, n⁆ := by
  classical
  -- the bracket `{g, H_n}` vanishes on the level set, so it restricts to zero on the slice
  have h0 : restrictSlice c κ f a (affinePoisson c hκ hκs g (hamiltonian c n)) = 0 := by
    refine restrictSlice_eq_zero_of_mem_levelIdeal (b := b) c hκ ha ?_
    rw [PoissonBracket.apply_mem_comm]
    refine (mem_normalizer_levelIdeal_iff c hκ hκs).1 hg n (LieSubalgebra.mem_baseChange_iff.2 ?_)
    rwa [← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical]
  have h := gradient_restrictSlice c κ f a (exists_isPoleBound q)
    (affinePoisson c hκ hκs g (hamiltonian c n)) j
  rw [h0, map_zero, Pi.zero_apply, ← differentialCurrent_d,
    ← PoissonBracket.completedKoszulBracket_d_d _ (continuous_affinePoisson c hκ hκs),
    differentialCurrent_completedKoszulBracket, differentialCurrentDeriv_d_hamiltonian,
    differentialCurrent_d, differentialCurrent_d, gradientCurrent_hamiltonian, add_zero, map_sub,
    eq_comm, sub_eq_zero] at h
  exact h.symm

include hκb t in
/-- **Gradient currents and normal forms**: the gradient current at the oper with coordinates `q` of
a function which is invariant on the level set differs by a current with values in `𝔫` from the
currents `x` with the same pairings with the `p j` whose covariant derivative has values in
`𝔟`. -/
theorem gradientCurrent_sub_mem_baseChange_layer_two [DecidableEq ν]
    {g : LaurentCoordinateAlgebra ι K} (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)))
    {x : currentAlgebra K 𝔤} (hx : ∇ x ∈ 𝔟ₜ)
    (hxg : ∀ j, κ.baseChange K⸨X⸩ x (1 ⊗ₜ (p j : 𝔤)) =
      gradient q hq (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g) j) :
    gradientCurrent c κ A_q g - x ∈ 𝔫ₜ := by
  have hA := t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q
  have h := sub_mem (adConnection_gradientCurrent_mem_baseChange_layer_zero c hκ hκs hκb.injective
    hg ((mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective).2 hA)) hx
  rw [← map_sub, vectorFieldDerivation_one] at h
  refine (t.mem_baseChange_layer_two_iff hA hκ hκb p.span_range_coe h).2 fun j ↦ ?_
  rw [map_sub, LinearMap.sub_apply, hxg, (LinearMap.BilinForm.isSymm_baseChange K⸨X⸩ hκs).eq,
    gradient_restrictSlice, sub_self]

end Gradient

/-- **The gradient of the Drinfeld–Sokolov bracket**: let `x` and `y` be currents with
`∇ x = ∑ j, r j ⊗ p j` and `∇ y = ∑ j, s j ⊗ p j` whose pairings with the `p j` are the gradients of
`u` and `v` at `q`. Then the gradient of `{u, v}` at `q` has the components
`κ([x, y], p j) + ∂_r (∇_j v) - ∂_s (∇_j u)`. -/
theorem gradient_drinfeldSokolovOperPoisson [DecidableEq ν] {u v : LaurentCoordinateAlgebra ν K}
    {x y : currentAlgebra K 𝔤} {r s : ν → K⸨X⸩} (hr : ∃ N, IsPoleBound r N)
    (hs : ∃ N, IsPoleBound s N) (hx : ∇ x = ∑ j, r j ⊗ₜ (p j : 𝔤))
    (hy : ∇ y = ∑ j, s j ⊗ₜ (p j : 𝔤))
    (hxu : ∀ j, κ.baseChange K⸨X⸩ x (1 ⊗ₜ (p j : 𝔤)) = gradient q hq u j)
    (hyv : ∀ j, κ.baseChange K⸨X⸩ y (1 ⊗ₜ (p j : 𝔤)) = gradient q hq v j) (j : ν) :
    gradient q hq (drinfeldSokolovOperPoisson c hκ hκs hκb t p u v) j =
      κ.baseChange K⸨X⸩ ⁅x, y⁆ (1 ⊗ₜ (p j : 𝔤)) +
        CompletedDifferential.valueDeriv q hq r hr (d ν K v) j -
        CompletedDifferential.valueDeriv q hq s hs (d ν K u) j := by
  classical
  have := Module.Finite.finite_basis c
  have := Fintype.ofFinite ι
  have hκs' := LinearMap.BilinForm.isSymm_baseChange K⸨X⸩ hκs
  have hU := extendSlice_mem_normalizer c hκ hκs hκb t p u
  have hV := extendSlice_mem_normalizer c hκ hκs hκb t p v
  set U := extendSlice c hκb t p u
  set V := extendSlice c hκb t p v
  have hu : restrictSlice c κ f (fun j ↦ (p j : 𝔤)) U = u := restrictSlice_extendSlice hκb t p u
  have hv : restrictSlice c κ f (fun j ↦ (p j : 𝔤)) V = v := restrictSlice_extendSlice hκb t p v
  have hp (j : ν) := t.ker_ad_e_le_layer_zero (p j).property
  have hsum (a : ν → K⸨X⸩) : ∑ j, a j ⊗ₜ (p j : 𝔤) ∈ 𝔟ₜ :=
    sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (hp j)
  have hn := gradientCurrent_sub_mem_baseChange_layer_two hκ hκs c hκb p hq t hU (hx ▸ hsum r)
    fun j ↦ (hxu j).trans (by rw [hu])
  have hm := gradientCurrent_sub_mem_baseChange_layer_two hκ hκs c hκb p hq t hV (hy ▸ hsum s)
    fun j ↦ (hyv j).trans (by rw [hv])
  have hnm : κ.baseChange K⸨X⸩ (1 ⊗ₜ (p j : 𝔤))
      ⁅gradientCurrent c κ A_q U - x, gradientCurrent c κ A_q V - y⁆ = 0 :=
    hκ.baseChange_apply_eq_zero_of_mem_ofEigenspaceAd_layer (i := 0) (j := 2 + 2) (by norm_num)
      (Submodule.tmul_mem_baseChange_of_mem _ (hp j))
      (Submodule.lie_mem_baseChange (LieFiltration.lie_mem _) hn hm)
  have hUn := baseChange_differentialCurrentDeriv_adConnection_of_mem_normalizer hκ hκs c hp q
    hU hm j
  have hVn := baseChange_differentialCurrentDeriv_adConnection_of_mem_normalizer hκ hκs c hp q
    hV hn j
  rw [← hu, ← hv, drinfeldSokolovOperPoisson_restrictSlice c hκ hκs hκb t p hU hV,
    gradient_restrictSlice, valueDeriv_d_restrictSlice, valueDeriv_d_restrictSlice,
    ← differentialCurrent_d,
    ← PoissonBracket.completedKoszulBracket_d_d _ (continuous_affinePoisson c hκ hκs),
    differentialCurrent_completedKoszulBracket, differentialCurrent_d, differentialCurrent_d,
    ← hx, ← hy, hκs'.eq ⁅x, y⁆]
  set X := gradientCurrent c κ A_q U
  set Y := gradientCurrent c κ A_q V
  have hD (B B' : currentAlgebra K 𝔤) (ζ : CompletedDifferential ι K) :
      differentialCurrentDeriv c κ A_q (∇ B) ζ = differentialCurrentDeriv c κ A_q (∇ B') ζ +
        differentialCurrentDeriv c κ A_q (∇ (B - B')) ζ := by
    rw [← differentialCurrentDeriv_add_direction, ← map_add, add_sub_cancel]
  have hbr : ⁅X, Y⁆ = ⁅x, y⁆ - ⁅Y, X - x⁆ + ⁅X, Y - y⁆ - ⁅X - x, Y - y⁆ := by
    simp only [lie_sub, sub_lie, ← lie_skew Y X, ← lie_skew Y x]
    abel
  rw [hD X x, hD Y y, hbr, map_sub, map_add, map_sub, map_add, map_sub, map_add, map_add, hUn, hVn,
    hnm]
  ring

/-- **The bracket of continuous differentials on the opers**: let `x` and `y` be currents whose
classes are the images of `ξ` and `η` in the algebroid fibre at the oper with coordinates `q`, and
which are tangent to the space of normal forms, `-∇ x = ∑ j, r j ⊗ p j` and
`-∇ y = ∑ j, s j ⊗ p j`. Then the value of `[ξ, η]` at `q` has the components
`κ([x, y], p j) + ∂_r η(q)_j - ∂_s ξ(q)_j`. -/
theorem valueAt_completedKoszulBracket_drinfeldSokolovOperPoisson
    {ξ η : CompletedDifferential ν K} {x y : currentAlgebra K 𝔤} {r s : ν → K⸨X⸩}
    (hr : ∃ N, IsPoleBound r N) (hs : ∃ N, IsPoleBound s N)
    (hx : -∇ x = ∑ j, r j ⊗ₜ (p j : 𝔤)) (hy : -∇ y = ∑ j, s j ⊗ₜ (p j : 𝔤))
    (hxξ : (cotangentToAlgebroidFiber hκ hκb p hq t ξ).val = Submodule.Quotient.mk x)
    (hyη : (cotangentToAlgebroidFiber hκ hκb p hq t η).val = Submodule.Quotient.mk y) (j : ν) :
    CompletedDifferential.valueAt q hq ((drinfeldSokolovOperPoisson c hκ hκs hκb t
        p).completedKoszulBracket (continuous_drinfeldSokolovOperPoisson c hκ hκs hκb t p) ξ η) j =
      κ.baseChange K⸨X⸩ ⁅x, y⁆ (1 ⊗ₜ (p j : 𝔤)) +
        CompletedDifferential.valueDeriv q hq r hr η j -
        CompletedDifferential.valueDeriv q hq s hs ξ j := by
  classical
  -- every differential has a unique representative `Z` with `∇ Z` in the centralizer of `e`
  choose Z a hZ hZζ using
    exists_neg_adConnection_eq_sum_tmul_and_cotangentToAlgebroidFiber_eq_mk hκ hκb p hq t
  have hmem {z : currentAlgebra K 𝔤} {a : ν → K⸨X⸩} (hz : -∇ z = ∑ j, a j ⊗ₜ (p j : 𝔤)) :
      ∇ z ∈ (ad K 𝔤 e).ker.baseChange K⸨X⸩ :=
    neg_mem_iff.1 (hz ▸ sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (p j).property)
  have hpair {ζ : CompletedDifferential ν K} {z : currentAlgebra K 𝔤} :=
    baseChange_apply_eq_neg_valueAt_of_cotangentToAlgebroidFiber_eq_mk hκ hκb p hq t (ξ := ζ)
      (x := z)
  have huniq {ζ : CompletedDifferential ν K} {z : currentAlgebra K 𝔤} {a : ν → K⸨X⸩}
      (hz : -∇ z = ∑ j, a j ⊗ₜ (p j : 𝔤))
      (hzζ : (cotangentToAlgebroidFiber hκ hκb p hq t ζ).val = Submodule.Quotient.mk z) :
      z = Z ζ :=
    eq_of_adConnection_mem_of_forall_baseChange_apply_eq hκ hκb p t (hmem hz) (hmem (hZ ζ))
      fun j ↦ by rw [hpair hzζ, hpair (hZζ ζ)]
  have hsnd {ζ : CompletedDifferential ν K} {z : currentAlgebra K 𝔤} {a : ν → K⸨X⸩}
      (ha : ∃ N, IsPoleBound a N) (hz : -∇ z = ∑ j, a j ⊗ₜ (p j : 𝔤))
      (hzζ : (cotangentToAlgebroidFiber hκ hκb p hq t ζ).val = Submodule.Quotient.mk z)
      (u : LaurentCoordinateAlgebra ν K) := by
    simpa using congrArg snd
      (evalFirstOrder_eq_of_neg_adConnection_eq_sum_tmul hκ hκs c hκb p hq t ha hz hzζ u)
  have hcoeff (z : currentAlgebra K 𝔤) (n : ℤ) :
      (κ.baseChange K⸨X⸩ z (1 ⊗ₜ (p j : 𝔤))).coeff n =
        residueProductPairing K 𝔤 κ z (HahnSeries.single (-1 - n) 1 ⊗ₜ (p j : 𝔤)) := by
    simp [residueProductPairing_single_tmul_right]
  ext n
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, hcoeff, huniq hx hxξ, huniq hy hyη]
  refine PoissonBracket.coeff_valueAt_completedKoszulBracket _ _ hq
    (φ := fun ξ η ↦ residueProductPairing K 𝔤 κ ⁅Z ξ, Z η⁆
      (HahnSeries.single (-1 - n) 1 ⊗ₜ (p j : 𝔤)))
    (fun η ↦ ?_) (fun ξ ↦ ?_) (fun l m l' m' ↦ ?_) hr hs (hsnd hr hx hxξ) (hsnd hs hy hyη)
  · obtain ⟨u, hu⟩ := exists_forall_residueProductPairing_lie_eq_sum hκ hκb p hq t (Z η)
      (HahnSeries.single (-1 - n) 1 ⊗ₜ (p j : 𝔤))
    exact ⟨u, fun ξ ↦ hu ξ _ (hmem (hZ ξ)) (hZζ ξ)⟩
  · obtain ⟨u, hu⟩ := exists_forall_residueProductPairing_lie_eq_sum hκ hκb p hq t (Z ξ)
      (HahnSeries.single (-1 - n) 1 ⊗ₜ (p j : 𝔤))
    exact ⟨-u, fun η ↦ by
      rw [← lie_skew, map_neg, LinearMap.neg_apply, hu η _ (hmem (hZ η)) (hZζ η)]; simp⟩
  · -- on the differentials of the coordinates this is the formula for the gradient of the bracket
    have h := gradient_drinfeldSokolovOperPoisson hκ hκs c hκb p hq t (u := coord l m)
      (v := coord l' m') (x := -Z (d ν K (coord l m))) (y := -Z (d ν K (coord l' m')))
      (exists_isPoleBound _) (exists_isPoleBound _) ((map_neg _ _).trans (hZ _))
      ((map_neg _ _).trans (hZ _))
      (fun j ↦ by simp [hpair (hZζ _)]) (fun j ↦ by simp [hpair (hZζ _)]) j
    rw [CompletedDifferential.valueAt_d, h, ← hcoeff]
    simp

/-- **The map to the algebroid fibre intertwines the brackets.** Let `x` and `y` be currents whose
classes are the images of `ξ` and `η` at the oper with coordinates `q`, and which are tangent to the
space of normal forms, `-∇ x = ∑ j, r j ⊗ p j` and `-∇ y = ∑ j, s j ⊗ p j`. Let `y₁` be a
first-order variation of `y` along `r`: to first order in `ε`, the class of `y + ε y₁` is the image
of `η` at the oper with coordinates `q + ε r`. Similarly, let `x₁` be a first-order variation of `x`
along `s`. Then the image of `[ξ, η]` is the class of `-[x, y] + y₁ - x₁`, which is the bracket of
the sections `x` and `y` of the isomonodromy algebroid.

The two conditions on `y₁` are the coefficients of `ε` in the characterization
`TauCeti.CurrentAlgebra.cotangentToAlgebroidFiber_eq_mk_iff` of the image at `q + ε r`. Such
currents exist by `IsSl2Triple.exists_add_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq`.
-/
theorem cotangentToAlgebroidFiber_completedKoszulBracket
    {ξ η : CompletedDifferential ν K} {x y x₁ y₁ : currentAlgebra K 𝔤} {r s : ν → K⸨X⸩}
    (hr : ∃ N, IsPoleBound r N) (hs : ∃ N, IsPoleBound s N)
    (hx : -∇ x = ∑ j, r j ⊗ₜ (p j : 𝔤)) (hy : -∇ y = ∑ j, s j ⊗ₜ (p j : 𝔤))
    (hxξ : (cotangentToAlgebroidFiber hκ hκb p hq t ξ).val = Submodule.Quotient.mk x)
    (hyη : (cotangentToAlgebroidFiber hκ hκb p hq t η).val = Submodule.Quotient.mk y)
    (hx₁ : ∇ x₁ + ⁅∑ j, s j ⊗ₜ[K] (p j : 𝔤), x⁆ ∈ 𝔟ₜ)
    (hy₁ : ∇ y₁ + ⁅∑ j, r j ⊗ₜ[K] (p j : 𝔤), y⁆ ∈ 𝔟ₜ)
    (hx₁ξ : ∀ j, κ.baseChange K⸨X⸩ x₁ (1 ⊗ₜ (p j : 𝔤)) =
      -CompletedDifferential.valueDeriv q hq s hs ξ j)
    (hy₁η : ∀ j, κ.baseChange K⸨X⸩ y₁ (1 ⊗ₜ (p j : 𝔤)) =
      -CompletedDifferential.valueDeriv q hq r hr η j) :
    (cotangentToAlgebroidFiber hκ hκb p hq t ((drinfeldSokolovOperPoisson c hκ hκs hκb t
        p).completedKoszulBracket (continuous_drinfeldSokolovOperPoisson c hκ hκs hκb t p)
          ξ η)).val = Submodule.Quotient.mk (-⁅x, y⁆ + y₁ - x₁) := by
  -- `∇` is a derivation, so the terms with `r` and `s` cancel
  have hmem : ∇ (-⁅x, y⁆ + y₁ - x₁) ∈ 𝔟ₜ := by
    have h : ∇ (-⁅x, y⁆ + y₁ - x₁) = (∇ y₁ + ⁅-∇ x, y⁆) - (∇ x₁ + ⁅-∇ y, x⁆) := by
      rw [map_sub, map_add, map_neg, LieDerivation.apply_lie_eq_add, neg_lie, neg_lie,
        lie_skew x (∇ y)]
      abel
    rw [h, hx, hy]
    exact sub_mem hy₁ hx₁
  rw [vectorFieldDerivation_one] at hmem
  refine congrArg Subtype.val ((cotangentToAlgebroidFiber_eq_mk_iff hκ hκb p hq t
    ((t.mk_mem_ker_quotientAdConnection_iff _).2 hmem)).2 fun j ↦ ?_)
  rw [valueAt_completedKoszulBracket_drinfeldSokolovOperPoisson hκ hκs c hκb p hq t hr hs hx hy
    hxξ hyη]
  simp only [map_sub, map_add, map_neg, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, hx₁ξ, hy₁η]
  ring

/-- **The bracket on the stabilizers**: if the images of `ξ` and `η` at an oper are the classes of
the horizontal currents `x` and `y`, `∇ x = ∇ y = 0`, so that the anchor vanishes on both, then the
image of `[ξ, η]` is the class of `-[x, y]`. -/
theorem cotangentToAlgebroidFiber_completedKoszulBracket_of_adConnection_eq_zero
    {ξ η : CompletedDifferential ν K} {x y : currentAlgebra K 𝔤} (hx : ∇ x = 0) (hy : ∇ y = 0)
    (hxξ : (cotangentToAlgebroidFiber hκ hκb p hq t ξ).val = Submodule.Quotient.mk x)
    (hyη : (cotangentToAlgebroidFiber hκ hκb p hq t η).val = Submodule.Quotient.mk y) :
    (cotangentToAlgebroidFiber hκ hκb p hq t ((drinfeldSokolovOperPoisson c hκ hκs hκb t
        p).completedKoszulBracket (continuous_drinfeldSokolovOperPoisson c hκ hκs hκb t p)
          ξ η)).val = Submodule.Quotient.mk (-⁅x, y⁆) := by
  simpa using cotangentToAlgebroidFiber_completedKoszulBracket hκ hκs c hκb p hq t (r := 0) (s := 0)
    (x₁ := 0) (y₁ := 0) (exists_isPoleBound _) (exists_isPoleBound _) (by simp [hx]) (by simp [hy])
    hxξ hyη (by simp) (by simp) (by simp) (by simp)

end TauCeti.CurrentAlgebra
