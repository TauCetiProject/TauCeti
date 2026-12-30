/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange

/-!
# The algebroid fibre of an oper

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero, let `F_i` be the sum of the eigenspaces of `ad h` for the eigenvalues at least
`i`, and let `B` be a commutative `K`-algebra with a derivation `δ`. Let `a ∈ B ⊗ 𝔤` be such that
`a - f` lies in `B ⊗ F_0`. The adjoint connection `∇ x = δ x + [a, x]` lowers weights by at most
`2`, so it induces a `K`-linear map

`B ⊗ 𝔤 / B ⊗ F_2 → B ⊗ 𝔤 / B ⊗ F_0`

(`IsSl2Triple.quotientAdConnection`). If the triple is principal, `F_0` is the Borel subalgebra `𝔟`
and `F_2` its nilradical `𝔫`; for `B = K((t))` the connection `d + a dt` is an oper, and the kernel
of this map is the fibre at this oper of the isomonodromy Lie algebroid.

The main result (`IsSl2Triple.algebroidFibreEquiv`) computes the kernel. Let `κ` be a nondegenerate
invariant form on `𝔤`, not necessarily symmetric, and let `p` be a basis of `ker (ad e)`. Then the
pairings with the `p j` identify the kernel with the tuples of elements of `B`:

`ker (B ⊗ 𝔤 / B ⊗ F_2 → B ⊗ 𝔤 / B ⊗ F_0) ≃ (ν → B)`, `x ↦ (κ(x, p j))_j`.

For `B = K((t))` the right-hand side is the space of cotangent vectors of the space of opers in its
Drinfeld–Sokolov coordinates. This is used in
`TauCeti.Algebra.Lie.Current.HamiltonianReduction.Cotangent`.

**Proof.** The orthogonal complement of `ker (ad e)` is the range of `ad e`. The operator `∇` agrees
with `ad f` up to terms which lower the weights less, and `ad f` is injective on the range of `ad e`
with `𝔤 = ad f (range (ad e)) ⊕ ker (ad e)`. If the pairings of `x` vanish, `x` lies in the
range of `ad e`, and as `∇ x` has nonnegative weight, the weight of `x` can be increased step by
step to `2`. Conversely, every tuple is given by some `x`, and by successive approximation there is
an `x'` in the range of `ad e` such that `∇ (x + x')` lies in `B ⊗ ker (ad e)`, which is contained
in `B ⊗ F_0`.

## Main definitions

* `IsSl2Triple.quotientAdConnection`: the map `B ⊗ 𝔤 / B ⊗ F_2 → B ⊗ 𝔤 / B ⊗ F_0` induced by `∇`.
* `IsSl2Triple.centralizerPairing`: the pairings with elements of `ker (ad e)`, on
  `B ⊗ 𝔤 / B ⊗ F_2`.
* `IsSl2Triple.algebroidFibreEquiv`: the isomorphism of the kernel with the tuples `ν → B`.

## Main results

* `IsSl2Triple.exists_mem_range_ad_e_add_adConnection_mem_ker_ad_e`: modulo the image under `∇` of
  the range of `ad e`, every element lies in the centralizer of `e`.
* `IsSl2Triple.mem_baseChange_layer_two_iff`: if `∇ x` has nonnegative weight, then `x` has weight
  at least `2` if and only if its pairings with `ker (ad e)` vanish.
* `IsSl2Triple.exists_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq`: every element of
  the kernel has a representative `x` with `∇ x` in `B ⊗ ker (ad e)`.
* `IsSl2Triple.algebroidFibreEquiv_mk_map`: the isomorphism is natural in `(B, δ)`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2 and §4.4, for the
  description of the cotangent space of the opers on the punctured disc and of the isomonodromy
  algebroid by the kernel of `𝔤 / 𝔫 → 𝔤 / 𝔟`.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.4, for the normal form of opers with values in `f + ker (ad e)`.
-/

public section

open LieAlgebra TauCeti Module
open scoped TensorProduct

namespace IsSl2Triple

variable {K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {h e f : 𝔤} (t : IsSl2Triple h e f)
  {B : Type*} [CommRing B] [Algebra K B] (δ : Derivation K B B)

section

variable {a : B ⊗[K] 𝔤}
  (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B)

include t ha

/-- **Every element is congruent to one in the centralizer of `e`**: for `y` of weight at least `i`
there is an `x` in the range of `ad e`, of weight at least `i + 2`, such that `y + ∇ x` lies in the
centralizer of `e`. -/
theorem exists_mem_range_ad_e_add_adConnection_mem_ker_ad_e {i : ℤ} {y : B ⊗[K] 𝔤}
    (hy : y ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
    ∃ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer (i + 2) ⊓ (ad K 𝔤 e).range).baseChange B,
      y + (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈ (ad K 𝔤 e).ker.baseChange B := by
  obtain ⟨-, N, -, hN⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  -- Replacing the connection by the bracket with `f` leaves an error of larger weight.
  suffices key : ∀ (m : ℕ) (i : ℤ), N ≤ i + m →
      ∀ y ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B,
        ∃ x ∈ ((LieFiltration.ofEigenspaceAd K h).layer (i + 2) ⊓ (ad K 𝔤 e).range).baseChange B,
          y + (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈
            (ad K 𝔤 e).ker.baseChange B from
    key (N - i).toNat i (by omega) y hy
  intro m
  induction m with
  | zero =>
    intro i hi y hy
    have hbot := (LieFiltration.ofEigenspaceAd K h).antitone (by simpa using hi)
    rw [hN, le_bot_iff] at hbot
    rw [hbot, Submodule.baseChange_bot, Submodule.mem_bot] at hy
    exact ⟨0, zero_mem _, by rw [hy, map_zero, zero_add]; exact zero_mem _⟩
  | succ m ih =>
    intro i hi y hy
    obtain ⟨x, hx, hxy⟩ := Submodule.exists_mem_baseChange_add_lie_mem
      (fun _ ↦ t.exists_mem_layer_inf_range_ad_e_add_lie_mem_ker_ad_e) hy
    obtain ⟨z, hz, hxz⟩ := ih (i + 2) (by push_cast at hi; omega) _
      (neg_mem (adConnection_sub_lie_mem_baseChange_layer δ ha
        (Submodule.baseChange_mono B inf_le_left hx)))
    refine ⟨z - x, sub_mem (Submodule.baseChange_mono B (inf_le_inf_right _
      (LieFiltration.antitone _ (by omega))) hz) hx, ?_⟩
    convert add_mem hxy hxz using 1
    rw [map_sub, ← lie_skew x (1 ⊗ₜ f)]
    abel

/-- An element `x` of the range of `ad e` for which `∇ x` has nonnegative weight has weight at least
`2`. -/
theorem mem_baseChange_layer_two_of_mem_range_ad_e {x : B ⊗[K] 𝔤}
    (hx : x ∈ (ad K 𝔤 e).range.baseChange B)
    (hxa : (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B := by
  obtain ⟨M, _, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  -- A lower bound `i ≤ 0` for the weight of `x` can be improved to `i + 2`.
  have step {i j : ℤ} (hi : i ≤ 0) (hij : i + 2 = j)
      (hxi : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
      x ∈ ((LieFiltration.ofEigenspaceAd K h).layer j).baseChange B := by
    refine hij ▸ t.mem_baseChange_layer_add_two_of_mem_range_ad_e_of_lie_mem hx ?_
    have hxf := sub_mem (Submodule.baseChange_mono B (LieFiltration.antitone _ hi) hxa)
      (adConnection_sub_lie_mem_baseChange_layer δ ha hxi)
    rw [sub_sub_cancel] at hxf
    rw [← lie_skew x (1 ⊗ₜ f)]
    exact neg_mem hxf
  suffices key : ∀ (m : ℕ) (i : ℤ), 0 ≤ i + m →
      x ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B →
        x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B from
    key (-M).toNat M (by omega) (by rw [hM, Submodule.baseChange_top]; exact Submodule.mem_top)
  intro m
  induction m with
  | zero =>
    exact fun i hi hxi ↦ step le_rfl (zero_add 2)
      (Submodule.baseChange_mono B (LieFiltration.antitone _ (by simpa using hi)) hxi)
  | succ m ih =>
    intro i hi hxi
    obtain hi' | hi' := le_total 0 i
    · exact ih i (by omega) hxi
    · exact ih (i + 2) (by push_cast at hi; omega) (step hi' rfl hxi)

end

/-! ### The fibre and its dual description -/

section Fibre

variable {δ} {a : B ⊗[K] 𝔤}
  (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B)

variable (δ) in
omit [CharZero K] [FiniteDimensional K 𝔤] in
/-- **The map `B ⊗ 𝔤 / B ⊗ F_2 → B ⊗ 𝔤 / B ⊗ F_0` induced by the adjoint connection**
`∇ x = δ x + [a, x]`, where `a - f` lies in `B ⊗ F_0`. For a principal triple this is the map from
`B ⊗ 𝔤 / B ⊗ 𝔫` to `B ⊗ 𝔤 / B ⊗ 𝔟`. It is `K`-linear, but not `B`-linear. -/
noncomputable def quotientAdConnection :
    (B ⊗[K] 𝔤 ⧸ (((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B).restrictScalars K) →ₗ[K]
      B ⊗[K] 𝔤 ⧸ (((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B).restrictScalars K :=
  Submodule.mapQ _ _ ((Lie.Derivation.ofDerivation 𝔤 δ).adConnection a).toLinearMap fun _ hx ↦
    adConnection_mem_baseChange_layer zero_le_two t.f_mem_ofEigenspaceAd_layer_neg_two δ ha hx

omit [CharZero K] [FiniteDimensional K 𝔤] in
/-- The induced map sends the class of `x` to the class of `δ x + [a, x]`. -/
@[simp]
theorem quotientAdConnection_mk (x : B ⊗[K] 𝔤) :
    t.quotientAdConnection δ ha (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x) :=
  (rfl)

omit [CharZero K] [FiniteDimensional K 𝔤] in
/-- The class of `x` lies in the kernel if and only if `∇ x` has nonnegative weight. -/
theorem mk_mem_ker_quotientAdConnection_iff {x : B ⊗[K] 𝔤} :
    Submodule.Quotient.mk x ∈ (t.quotientAdConnection δ ha).ker ↔
      (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈
        ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B := by
  rw [LinearMap.mem_ker, quotientAdConnection_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.restrictScalars_mem]

variable {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκb : Function.Bijective κ)
  {ν : Type*} (p : Basis ν K (ad K 𝔤 e).ker)

include t hκ in
/-- The pairing with the centralizer of `e` vanishes on the elements of weight at least `2`. -/
theorem baseChange_apply_one_tmul_eq_zero_of_mem_layer_two {x : B ⊗[K] 𝔤}
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B) {y : 𝔤}
    (hy : y ∈ (ad K 𝔤 e).ker) : κ.baseChange B x (1 ⊗ₜ y) = 0 :=
  hκ.baseChange_apply_eq_zero_of_mem_ofEigenspaceAd_layer two_pos hx
    (Submodule.tmul_mem_baseChange_of_mem 1 (t.ker_ad_e_le_layer_zero hy))

omit [FiniteDimensional K 𝔤] in
include t ha hκ hκb in
/-- For every tuple `q` there is an `x` with the pairings `κ(x, p j) = q j` such that `∇ x` lies in
the centralizer of `e`. -/
theorem exists_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq (q : ν → B) :
    ∃ x, (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈ (ad K 𝔤 e).ker.baseChange B ∧
      ∀ j, κ.baseChange B x (1 ⊗ₜ (p j : 𝔤)) = q j := by
  -- A space which is isomorphic to its dual has finite dimension.
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  obtain ⟨x, hx⟩ := LinearMap.BilinForm.exists_forall_baseChange_apply_one_tmul_eq hκb.surjective
    (p.linearIndependent.map' _ (Submodule.ker_subtype _)) q
  -- The correction by an element of `B ⊗ [e, 𝔤]` does not change the pairings.
  obtain ⟨M, -, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  obtain ⟨z, hz, hxz⟩ := t.exists_mem_range_ad_e_add_adConnection_mem_ker_ad_e δ ha (i := M)
    (y := (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x)
    (by rw [hM, Submodule.baseChange_top]; exact Submodule.mem_top)
  refine ⟨x + z, by rwa [map_add], fun j ↦ ?_⟩
  rw [map_add, LinearMap.add_apply,
    (hκ.mem_baseChange_range_ad_iff (LinearMap.flip_bijective_iff₂.2 hκb) p).1
      (Submodule.baseChange_mono B inf_le_right hz) j, add_zero]
  exact hx j

omit [FiniteDimensional K 𝔤] in
include t ha hκ hκb in
/-- If `∇ x` has nonnegative weight, then `x` has weight at least `2` if and only if its pairings
with the centralizer of `e` vanish. -/
theorem mem_baseChange_layer_two_iff {x : B ⊗[K] 𝔤}
    (hx : (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈
        ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B ↔
      ∀ j, κ.baseChange B x (1 ⊗ₜ (p j : 𝔤)) = 0 :=
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  ⟨fun h j ↦ t.baseChange_apply_one_tmul_eq_zero_of_mem_layer_two hκ h (p j).property, fun h ↦
    t.mem_baseChange_layer_two_of_mem_range_ad_e δ ha
      ((hκ.mem_baseChange_range_ad_iff (LinearMap.flip_bijective_iff₂.2 hκb) p).2 h) hx⟩

variable (B) in
/-- The pairings `(κ(x, p j))_j` with a family in the centralizer of `e`, as a linear map on the
quotient of `B ⊗ 𝔤` by the elements of weight at least `2`. -/
noncomputable def centralizerPairing (p : ν → (ad K 𝔤 e).ker) :
    (B ⊗[K] 𝔤 ⧸ (((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B).restrictScalars K)
      →ₗ[K] ν → B :=
  Submodule.liftQ _
    ((LinearMap.pi fun j ↦ (κ.baseChange B).flip (1 ⊗ₜ (p j : 𝔤))).restrictScalars K) fun _ hx ↦
      LinearMap.mem_ker.2 <| funext fun j ↦
        t.baseChange_apply_one_tmul_eq_zero_of_mem_layer_two hκ hx (p j).property

/-- The pairings of the class of `x` are the pairings `κ(x, p j)`. -/
@[simp]
theorem centralizerPairing_mk (p : ν → (ad K 𝔤 e).ker) (x : B ⊗[K] 𝔤) (j : ν) :
    t.centralizerPairing B hκ p (Submodule.Quotient.mk x) j = κ.baseChange B x (1 ⊗ₜ (p j : 𝔤)) :=
  (rfl)

variable (δ) in
omit [FiniteDimensional K 𝔤] in
/-- **The algebroid fibre is dual to the centralizer of `e`**: for a nondegenerate invariant form
`κ` and a basis `p` of the centralizer of `e`, the pairings `x ↦ (κ(x, p j))_j` are an isomorphism
from the kernel of `B ⊗ 𝔤 / B ⊗ F_2 → B ⊗ 𝔤 / B ⊗ F_0` onto the tuples of elements of `B`. -/
noncomputable def algebroidFibreEquiv : (t.quotientAdConnection δ ha).ker ≃ₗ[K] (ν → B) :=
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  LinearEquiv.ofBijective ((t.centralizerPairing B hκ p).domRestrict _) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun q ↦ ?_⟩
    · rintro ⟨x, hx⟩ h
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ?_)
      exact (t.mem_baseChange_layer_two_iff ha hκ hκb p
        ((t.mk_mem_ker_quotientAdConnection_iff ha).1 hx)).2 fun j ↦ congrFun h j
    · obtain ⟨x, hx, hxq⟩ := t.exists_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq ha hκ
        hκb p q
      exact ⟨⟨_, (t.mk_mem_ker_quotientAdConnection_iff ha).2
        (Submodule.baseChange_mono B t.ker_ad_e_le_layer_zero hx)⟩, funext hxq⟩

/-- The isomorphism is the restriction of `IsSl2Triple.centralizerPairing` to the kernel. -/
theorem algebroidFibreEquiv_apply (x : (t.quotientAdConnection δ ha).ker) :
    t.algebroidFibreEquiv δ ha hκ hκb p x = t.centralizerPairing B hκ p x :=
  (rfl)

omit [FiniteDimensional K 𝔤] in
/-- The isomorphism sends the class of `x` to the pairings `κ(x, p j)`. -/
@[simp]
theorem algebroidFibreEquiv_mk {x : B ⊗[K] 𝔤}
    (hx : Submodule.Quotient.mk x ∈ (t.quotientAdConnection δ ha).ker) (j : ν) :
    t.algebroidFibreEquiv δ ha hκ hκb p ⟨Submodule.Quotient.mk x, hx⟩ j =
      κ.baseChange B x (1 ⊗ₜ (p j : 𝔤)) :=
  (rfl)

/-! ### Naturality -/

variable {B' : Type*} [CommRing B'] [Algebra K B'] {δ' : Derivation K B' B'} (σ : B →ₐ[K] B')
  (hσ : ∀ s, δ' (σ s) = σ (δ s))
  (ha' : ExtendScalars.map σ LieHom.id a - 1 ⊗ₜ f ∈
    ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B')

omit [CharZero K] [FiniteDimensional K 𝔤] in
include hσ in
/-- A homomorphism `(B, δ) → (B', δ')` of algebras with derivation maps representatives of elements
of the kernel to representatives of elements of the kernel. -/
theorem mk_map_mem_ker_quotientAdConnection {x : B ⊗[K] 𝔤}
    (hx : Submodule.Quotient.mk x ∈ (t.quotientAdConnection δ ha).ker) :
    Submodule.Quotient.mk (ExtendScalars.map σ LieHom.id x) ∈
      (t.quotientAdConnection δ' ha').ker := by
  rw [mk_mem_ker_quotientAdConnection_iff] at hx ⊢
  rw [← LieHom.map_adConnection _ (Lie.Derivation.ofDerivation_map σ hσ LieHom.id x)]
  exact ExtendScalars.map_mem_baseChange σ (f := LieHom.id) (fun _ h ↦ h) hx

omit [FiniteDimensional K 𝔤] in
/-- **The isomorphism is natural** in the algebra with derivation. -/
theorem algebroidFibreEquiv_mk_map {x : B ⊗[K] 𝔤}
    (hx : Submodule.Quotient.mk x ∈ (t.quotientAdConnection δ ha).ker) (j : ν) :
    t.algebroidFibreEquiv δ' ha' hκ hκb p
        ⟨_, t.mk_map_mem_ker_quotientAdConnection ha σ hσ ha' hx⟩ j =
      σ (t.algebroidFibreEquiv δ ha hκ hκb p ⟨_, hx⟩ j) := by
  rw [algebroidFibreEquiv_mk, algebroidFibreEquiv_mk,
    ← LinearMap.BilinForm.baseChange_rTensor_rTensor, ExtendScalars.map_lieHomId_eq_rTensor]
  simp

end Fibre

end IsSl2Triple
