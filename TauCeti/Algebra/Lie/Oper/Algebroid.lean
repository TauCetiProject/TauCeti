/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.LinearAlgebra.Basis.Basic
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
and `F_2` its nilradical `𝔫`. If moreover `B = K((t))` and `δ = d/dt`, the connection `d + a dt` is
an oper on the punctured disc, and the kernel of this map is the fibre at this oper of the
isomonodromy Lie algebroid. For other triples and derivations, the kernel is only an algebraic
analogue of this fibre. The map and its kernel are defined over every commutative ring `K`.

The main result (`IsSl2Triple.algebroidFiberEquiv`) computes the kernel. Let `κ` be a nondegenerate
invariant form on `𝔤`, not necessarily symmetric, and let `p` be a basis of `ker (ad e)`. Then the
pairings with the `p j` identify the kernel with the tuples of elements of `B`:

`ker (B ⊗ 𝔤 / B ⊗ F_2 → B ⊗ 𝔤 / B ⊗ F_0) ≃ (ν → B)`, `x ↦ (κ(x, p j))_j`.

For a principal triple, `B = K((t))` and `δ = d/dt`, the right-hand side is the space of cotangent
vectors of the space of opers in its Drinfeld–Sokolov coordinates. This is used in
`TauCeti.Algebra.Lie.Current.HamiltonianReduction.Cotangent.Basic`.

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
* `IsSl2Triple.algebroidFiberEquiv`: the isomorphism of the kernel with the tuples `ν → B`.

## Main results

* `IsSl2Triple.exists_mem_range_ad_e_add_adConnection_mem_ker_ad_e`: modulo the image under `∇` of
  the range of `ad e`, every element lies in the centralizer of `e`.
* `IsSl2Triple.mem_baseChange_layer_add_two_of_mem_range_ad_e_of_adConnection_mem`: on the range of
  `ad e`, a lower bound `i` for the weight of `∇ x` gives the lower bound `i + 2` for that of `x`.
* `IsSl2Triple.mem_baseChange_layer_two_iff`: if `∇ x` has nonnegative weight, then `x` has weight
  at least `2` if and only if its pairings with `ker (ad e)` vanish.
* `IsSl2Triple.exists_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq`: for a linearly
  independent family `p` in `ker (ad e)` and every tuple `q` there is an `x` with
  `κ(x, p j) = q j` for all `j` and `∇ x` in `B ⊗ ker (ad e)`.
  `IsSl2Triple.exists_add_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq` is the
  inhomogeneous version, with `y + ∇ x` in `B ⊗ ker (ad e)`.
* `IsSl2Triple.eq_of_adConnection_mem_ker_ad_e_of_forall_baseChange_apply_eq`: if `p` spans
  `ker (ad e)`, this `x` is unique.
* `IsSl2Triple.mk_map_mem_ker_quotientAdConnection` and `IsSl2Triple.algebroidFiberEquiv_mk_map`:
  the kernel and the isomorphism are natural in `(B, δ)`.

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

/-! ### The induced map on the quotients -/

section QuotientAdConnection

variable {K 𝔤 : Type*} [CommRing K] [LieRing 𝔤] [LieAlgebra K 𝔤] {h e f : 𝔤}
  (t : IsSl2Triple h e f) {B : Type*} [CommRing B] [Algebra K B] (δ : Derivation K B B)
  {a : B ⊗[K] 𝔤} (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B)

/-- **The map `B ⊗ 𝔤 / B ⊗ F_2 → B ⊗ 𝔤 / B ⊗ F_0` induced by the adjoint connection**
`∇ x = δ x + [a, x]`, where `a - f` lies in `B ⊗ F_0`. For a principal triple this is the map from
`B ⊗ 𝔤 / B ⊗ 𝔫` to `B ⊗ 𝔤 / B ⊗ 𝔟`. It is `K`-linear, but in general not `B`-linear, as
`∇ (s x) = s ∇ x + δ(s) x` for `s ∈ B` (`Derivation.ofDerivation_adConnection_smul`). -/
noncomputable def quotientAdConnection :
    (B ⊗[K] 𝔤 ⧸ (((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B).restrictScalars K) →ₗ[K]
      B ⊗[K] 𝔤 ⧸ (((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B).restrictScalars K :=
  Submodule.mapQ _ _ ((Lie.Derivation.ofDerivation 𝔤 δ).adConnection a).toLinearMap <|
    le_iff_mem_imp_mem.2 fun x hx ↦ by
      rw [Submodule.restrictScalars_mem] at hx
      rw [Submodule.mem_comap, LieDerivation.coeFn_coe, Submodule.restrictScalars_mem]
      simpa only [sub_self] using δ.ofDerivation_adConnection_mem_baseChange_layer zero_le_two
        t.f_mem_ofEigenspaceAd_layer_neg_two ha hx

variable {δ}

/-- The induced map sends the class of `x` to the class of `δ x + [a, x]`. -/
@[simp]
theorem quotientAdConnection_mk (x : B ⊗[K] 𝔤) :
    t.quotientAdConnection δ ha (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x) := by
  rw [quotientAdConnection, Submodule.mapQ_apply, LieDerivation.coeFn_coe]

/-- The class of `x` lies in the kernel if and only if `∇ x` has nonnegative weight. -/
theorem mk_mem_ker_quotientAdConnection_iff {x : B ⊗[K] 𝔤} :
    Submodule.Quotient.mk x ∈ (t.quotientAdConnection δ ha).ker ↔
      (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈
        ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B := by
  rw [LinearMap.mem_ker, quotientAdConnection_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.restrictScalars_mem]

/-- **Naturality of the kernel**: a homomorphism `(B, δ) → (B', δ')` of algebras with derivation
maps representatives of elements of the kernel to representatives of elements of the kernel. -/
theorem mk_map_mem_ker_quotientAdConnection {B' : Type*} [CommRing B'] [Algebra K B']
    {δ' : Derivation K B' B'} (σ : B →ₐ[K] B') (hσ : ∀ s, δ' (σ s) = σ (δ s)) {x : B ⊗[K] 𝔤}
    (hx : Submodule.Quotient.mk x ∈ (t.quotientAdConnection δ ha).ker) :
    Submodule.Quotient.mk (ExtendScalars.map σ LieHom.id x) ∈
      (t.quotientAdConnection δ' (ExtendScalars.map_sub_one_tmul_mem_baseChange σ ha)).ker := by
  rw [mk_mem_ker_quotientAdConnection_iff] at hx ⊢
  rw [← LieHom.map_adConnection _ (Lie.Derivation.ofDerivation_map σ hσ LieHom.id x)]
  exact ExtendScalars.map_mem_baseChange σ (f := LieHom.id) (fun _ h ↦ h) hx

end QuotientAdConnection

/-! ### The adjoint connection and the decomposition `𝔤 = [e, 𝔤] ⊕ ker (ad f)` -/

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
  obtain ⟨x, hx, hxy⟩ := t.exists_mem_baseChange_layer_inf_range_ad_e_add_mem_ker_ad_e
    (-((Lie.Derivation.ofDerivation 𝔤 δ).adConnection a : B ⊗[K] 𝔤 →+ B ⊗[K] 𝔤))
    (fun j x hx ↦ by
      have h := neg_mem (δ.ofDerivation_adConnection_sub_lie_mem_baseChange_layer ha hx)
      rw [neg_sub', lie_skew] at h
      rwa [neg_apply, AddMonoidHom.coe_ofClass])
    hy
  rw [neg_apply, AddMonoidHom.coe_ofClass] at hxy
  exact ⟨-x, neg_mem hx, by rwa [map_neg]⟩

/-- **A lower bound for the weight of `∇ x` gives one for `x`** on the range of `ad e`: an
element `x` of the range of `ad e` for which `∇ x` has weight at least `i` has weight at least
`i + 2`. -/
theorem mem_baseChange_layer_add_two_of_mem_range_ad_e_of_adConnection_mem {i : ℤ} {x : B ⊗[K] 𝔤}
    (hx : x ∈ (ad K 𝔤 e).range.baseChange B)
    (hxa : (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈
      ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
    x ∈ ((LieFiltration.ofEigenspaceAd K h).layer (i + 2)).baseChange B := by
  obtain ⟨M, _, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  -- A lower bound `k ≤ i` for the weight of `x` can be improved to `k + 2`.
  have step {k : ℤ} (hk : k ≤ i)
      (hxk : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer k).baseChange B) :
      x ∈ ((LieFiltration.ofEigenspaceAd K h).layer (k + 2)).baseChange B := by
    refine t.mem_baseChange_layer_add_two_of_mem_range_ad_e_of_lie_mem hx ?_
    have hxf := sub_mem (Submodule.baseChange_mono B (LieFiltration.antitone _ hk) hxa)
      (δ.ofDerivation_adConnection_sub_lie_mem_baseChange_layer ha hxk)
    rw [sub_sub_cancel] at hxf
    rw [← lie_skew x (1 ⊗ₜ f)]
    exact neg_mem hxf
  suffices key : ∀ (m : ℕ) (k : ℤ), i ≤ k + m →
      x ∈ ((LieFiltration.ofEigenspaceAd K h).layer k).baseChange B →
        x ∈ ((LieFiltration.ofEigenspaceAd K h).layer (i + 2)).baseChange B from
    key (i - M).toNat M (by omega) (by rw [hM, Submodule.baseChange_top]; exact Submodule.mem_top)
  intro m
  induction m with
  | zero =>
    exact fun k hk hxk ↦ step le_rfl
      (Submodule.baseChange_mono B (LieFiltration.antitone _ (by simpa using hk)) hxk)
  | succ m ih =>
    intro k hk hxk
    obtain hk' | hk' := le_total i k
    · exact ih k (by omega) hxk
    · exact ih (k + 2) (by push_cast at hk; omega) (step hk' hxk)

end

/-! ### The dual description of the fibre -/

section Fibre

variable {δ} {a : B ⊗[K] 𝔤}
  (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B)

variable {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκb : Function.Bijective κ)
  {ν : Type*}

include t hκ in
/-- The pairing with the centralizer of `e` vanishes on the elements of weight at least `2`. -/
theorem baseChange_apply_one_tmul_eq_zero_of_mem_layer_two {x : B ⊗[K] 𝔤}
    (hx : x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B) {y : 𝔤}
    (hy : y ∈ (ad K 𝔤 e).ker) : κ.baseChange B x (1 ⊗ₜ y) = 0 :=
  hκ.baseChange_apply_eq_zero_of_mem_ofEigenspaceAd_layer two_pos hx
    (Submodule.tmul_mem_baseChange_of_mem 1 (t.ker_ad_e_le_layer_zero hy))

omit [FiniteDimensional K 𝔤] in
include t ha hκ hκb in
/-- For a linearly independent family `p` in the centralizer of `e`, every tuple `q` and every `y`
there is an `x` with the pairings `κ(x, p j) = q j` such that `y + ∇ x` lies in the centralizer
of `e`. -/
theorem exists_add_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq
    {p : ν → (ad K 𝔤 e).ker} (hp : LinearIndependent K p) (q : ν → B) (y : B ⊗[K] 𝔤) :
    ∃ x, y + (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈ (ad K 𝔤 e).ker.baseChange B ∧
      ∀ j, κ.baseChange B x (1 ⊗ₜ (p j : 𝔤)) = q j := by
  -- A space which is isomorphic to its dual has finite dimension.
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  obtain ⟨x, hx⟩ := LinearMap.BilinForm.exists_forall_baseChange_apply_one_tmul_eq hκb.surjective
    (hp.map' _ (Submodule.ker_subtype _)) q
  -- The correction by an element of `B ⊗ [e, 𝔤]` is orthogonal to the centralizer of `e`.
  obtain ⟨M, -, hM, -⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  obtain ⟨z, hz, hxz⟩ := t.exists_mem_range_ad_e_add_adConnection_mem_ker_ad_e δ ha (i := M)
    (y := y + (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x)
    (by rw [hM, Submodule.baseChange_top]; exact Submodule.mem_top)
  refine ⟨x + z, by rwa [map_add, ← add_assoc], fun j ↦ ?_⟩
  rw [map_add, LinearMap.add_apply,
    (hκ.mem_baseChange_range_ad_iff (LinearMap.flip_bijective_iff₂.2 hκb)
      (p := ((↑) : (ad K 𝔤 e).ker → 𝔤)) (by rw [Subtype.range_coe, Submodule.span_eq])).1
      (Submodule.baseChange_mono B inf_le_right hz) (p j), add_zero]
  exact hx j

omit [FiniteDimensional K 𝔤] in
include t ha hκ hκb in
/-- For a linearly independent family `p` in the centralizer of `e` and every tuple `q` there is an
`x` with the pairings `κ(x, p j) = q j` such that `∇ x` lies in the centralizer of `e`. -/
theorem exists_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq
    {p : ν → (ad K 𝔤 e).ker} (hp : LinearIndependent K p) (q : ν → B) :
    ∃ x, (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈ (ad K 𝔤 e).ker.baseChange B ∧
      ∀ j, κ.baseChange B x (1 ⊗ₜ (p j : 𝔤)) = q j := by
  simpa only [zero_add] using
    t.exists_add_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq ha hκ hκb hp q 0

omit [FiniteDimensional K 𝔤] in
include t ha hκ hκb in
/-- **Uniqueness**: an element `x` for which `∇ x` lies in the centralizer of `e` is determined by
its pairings with a family which spans the centralizer of `e`. -/
theorem eq_of_adConnection_mem_ker_ad_e_of_forall_baseChange_apply_eq {p : ν → 𝔤}
    (hp : Submodule.span K (Set.range p) = (ad K 𝔤 e).ker) {x x' : B ⊗[K] 𝔤}
    (hx : (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈ (ad K 𝔤 e).ker.baseChange B)
    (hx' : (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x' ∈ (ad K 𝔤 e).ker.baseChange B)
    (hxx' : ∀ j, κ.baseChange B x (1 ⊗ₜ p j) = κ.baseChange B x' (1 ⊗ₜ p j)) : x = x' := by
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  have hκb' := LinearMap.flip_bijective_iff₂.2 hκb
  obtain ⟨z, rfl⟩ : ∃ z, x = z + x' := ⟨x - x', by rw [sub_add_cancel]⟩
  have hz : (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a z ∈ (ad K 𝔤 e).ker.baseChange B := by
    simpa only [map_add, add_sub_cancel_right] using sub_mem hx hx'
  have hze : z ∈ (ad K 𝔤 e).range.baseChange B :=
    (hκ.mem_baseChange_range_ad_iff hκb' hp).2 fun j ↦ by simpa using hxx' j
  have hzu : (ad K 𝔤 e).ker.baseChange B ≤ LinearMap.ker (κ.baseChange B z) :=
    Submodule.baseChange_le_iff_le_comap.2 fun u hu ↦
      (hκ.mem_baseChange_range_ad_iff hκb' (p := ((↑) : (ad K 𝔤 e).ker → 𝔤))
        (by rw [Subtype.range_coe, Submodule.span_eq])).1 hze ⟨u, hu⟩
  obtain ⟨M, N, hM, hN⟩ := t.exists_ofEigenspaceAd_layer_eq_top_and_eq_bot (K := K)
  -- `z` is orthogonal to the elements of weight at least `i`, by descending induction on `i`
  have key (n : ℕ) : ∀ i : ℤ, N ≤ i + n →
      ∀ y ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B, κ.baseChange B z y = 0 := by
    induction n with
    | zero =>
      intro i hi y hy
      have hy := Submodule.baseChange_mono B (LieFiltration.antitone _ (by simpa using hi)) hy
      rw [hN, Submodule.baseChange_bot, Submodule.mem_bot] at hy
      rw [hy, map_zero]
    | succ n ih =>
      intro i hi y hy
      obtain ⟨w, hw, hyw⟩ := t.exists_mem_range_ad_e_add_adConnection_mem_ker_ad_e δ ha hy
      have h₁ := ih (i + 2) (by push_cast at hi; omega) w
        (Submodule.baseChange_mono B inf_le_left hw)
      have h₂ := hκ.baseChange_apply_eq_zero_of_mem_ker_ad_of_mem_range_ad hz
        (Submodule.baseChange_mono B inf_le_right hw)
      have h₃ := LinearMap.mem_ker.1 (hzu hyw)
      -- `0 = δ(κ(z, w)) = κ(∇ z, w) + κ(z, ∇ w)`
      have h₄ := κ.derivation_baseChange_apply δ z w
      have h₅ := hκ.baseChange B a z w
      simp only [LieDerivation.adConnection_apply, Lie.Derivation.ofDerivation_apply, map_add,
        LinearMap.add_apply, h₁, map_zero] at h₂ h₃ h₄ h₅
      linear_combination h₃ + h₄ + h₂ - h₅
  -- the extension of `κ` to `B ⊗ 𝔤` is nondegenerate
  have hκl : κ.SeparatingLeft :=
    LinearMap.separatingLeft_iff_ker_eq_bot.2 (LinearMap.ker_eq_bot.2 hκb.injective)
  rw [hκl.baseChange B z fun y ↦ key (N - M).toNat M (by omega) y
    (by rw [hM, Submodule.baseChange_top]; exact Submodule.mem_top), zero_add]

omit [FiniteDimensional K 𝔤] in
include t ha hκ hκb in
/-- If `∇ x` has nonnegative weight, then `x` has weight at least `2` if and only if its pairings
with a family which spans the centralizer of `e` vanish. -/
theorem mem_baseChange_layer_two_iff {p : ν → 𝔤}
    (hp : Submodule.span K (Set.range p) = (ad K 𝔤 e).ker) {x : B ⊗[K] 𝔤}
    (hx : (Lie.Derivation.ofDerivation 𝔤 δ).adConnection a x ∈
        ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    x ∈ ((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B ↔
      ∀ j, κ.baseChange B x (1 ⊗ₜ p j) = 0 :=
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  ⟨fun h j ↦ t.baseChange_apply_one_tmul_eq_zero_of_mem_layer_two hκ h
    (hp ▸ Submodule.subset_span ⟨j, rfl⟩), fun h ↦
    by simpa only [zero_add] using
      t.mem_baseChange_layer_add_two_of_mem_range_ad_e_of_adConnection_mem δ ha
        ((hκ.mem_baseChange_range_ad_iff (LinearMap.flip_bijective_iff₂.2 hκb) hp).2 h) hx⟩

variable (B) in
/-- The pairings `(κ(x, p j))_j` with a family in the centralizer of `e`, as a linear map on the
quotient of `B ⊗ 𝔤` by the elements of weight at least `2`. -/
noncomputable def centralizerPairing (p : ν → (ad K 𝔤 e).ker) :
    (B ⊗[K] 𝔤 ⧸ (((LieFiltration.ofEigenspaceAd K h).layer 2).baseChange B).restrictScalars K)
      →ₗ[K] ν → B :=
  Submodule.liftQ _
    ((LinearMap.pi fun j ↦ (κ.baseChange B).flip (1 ⊗ₜ (p j : 𝔤))).restrictScalars K) <|
      le_iff_mem_imp_mem.2 fun x hx ↦ LinearMap.mem_ker.2 <| funext fun j ↦ by
        rw [Submodule.restrictScalars_mem] at hx
        rw [LinearMap.restrictScalars_apply, LinearMap.pi_apply, LinearMap.BilinForm.flip_apply,
          t.baseChange_apply_one_tmul_eq_zero_of_mem_layer_two hκ hx (p j).property, Pi.zero_apply]

/-- The pairings of the class of `x` are the pairings `κ(x, p j)`. -/
@[simp]
theorem centralizerPairing_mk (p : ν → (ad K 𝔤 e).ker) (x : B ⊗[K] 𝔤) (j : ν) :
    t.centralizerPairing B hκ p (Submodule.Quotient.mk x) j =
      κ.baseChange B x (1 ⊗ₜ (p j : 𝔤)) := by
  rw [centralizerPairing, Submodule.liftQ_apply, LinearMap.restrictScalars_apply,
    LinearMap.pi_apply, LinearMap.BilinForm.flip_apply]

variable (p : Basis ν K (ad K 𝔤 e).ker)

include hκb in
/-- The pairings with a basis of the centralizer of `e` are bijective on the kernel of
`B ⊗ 𝔤 / B ⊗ F_2 → B ⊗ 𝔤 / B ⊗ F_0`. -/
private theorem bijective_domRestrict_centralizerPairing :
    Function.Bijective
      ((t.centralizerPairing B hκ p).domRestrict (t.quotientAdConnection δ ha).ker) := by
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun q ↦ ?_⟩
  · rintro ⟨x, hx⟩ h
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    rw [Submodule.restrictScalars_mem]
    exact (t.mem_baseChange_layer_two_iff ha hκ hκb p.span_range_coe
      ((t.mk_mem_ker_quotientAdConnection_iff ha).1 hx)).2 fun j ↦ by
        simpa only [LinearMap.domRestrict_apply, centralizerPairing_mk, Pi.zero_apply] using
          congrFun h j
  · obtain ⟨x, hx, hxq⟩ := t.exists_adConnection_mem_ker_ad_e_and_forall_baseChange_apply_eq ha hκ
      hκb p.linearIndependent q
    exact ⟨⟨_, (t.mk_mem_ker_quotientAdConnection_iff ha).2
      (Submodule.baseChange_mono B t.ker_ad_e_le_layer_zero hx)⟩, funext fun j ↦ by
        rw [LinearMap.domRestrict_apply, centralizerPairing_mk, hxq]⟩

variable (δ) in
omit [FiniteDimensional K 𝔤] in
/-- **The algebroid fibre is dual to the centralizer of `e`**: for a nondegenerate invariant form
`κ` and a basis `p` of the centralizer of `e`, the pairings `x ↦ (κ(x, p j))_j` are an isomorphism
from the kernel of `B ⊗ 𝔤 / B ⊗ F_2 → B ⊗ 𝔤 / B ⊗ F_0` onto the tuples of elements of `B`. -/
noncomputable def algebroidFiberEquiv : (t.quotientAdConnection δ ha).ker ≃ₗ[K] (ν → B) :=
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  .ofBijective _ (t.bijective_domRestrict_centralizerPairing ha hκ hκb p)

/-- The isomorphism is the restriction of `IsSl2Triple.centralizerPairing` to the kernel. -/
theorem algebroidFiberEquiv_apply (x : (t.quotientAdConnection δ ha).ker) :
    t.algebroidFiberEquiv δ ha hκ hκb p x = t.centralizerPairing B hκ p x := by
  simp only [algebroidFiberEquiv, LinearEquiv.ofBijective_apply, LinearMap.domRestrict_apply]

omit [FiniteDimensional K 𝔤] in
/-- The isomorphism sends the class of `x` to the pairings `κ(x, p j)`. -/
@[simp]
theorem algebroidFiberEquiv_mk {x : B ⊗[K] 𝔤}
    (hx : Submodule.Quotient.mk x ∈ (t.quotientAdConnection δ ha).ker) (j : ν) :
    t.algebroidFiberEquiv δ ha hκ hκb p ⟨Submodule.Quotient.mk x, hx⟩ j =
      κ.baseChange B x (1 ⊗ₜ (p j : 𝔤)) := by
  have := Basis.linearEquiv_dual_iff_finiteDimensional.1 ⟨.ofBijective κ hκb⟩
  rw [algebroidFiberEquiv_apply, centralizerPairing_mk]

omit [FiniteDimensional K 𝔤] in
/-- **The isomorphism is natural** in the algebra with derivation. -/
theorem algebroidFiberEquiv_mk_map {B' : Type*} [CommRing B'] [Algebra K B']
    {δ' : Derivation K B' B'} (σ : B →ₐ[K] B') (hσ : ∀ s, δ' (σ s) = σ (δ s)) {x : B ⊗[K] 𝔤}
    (hx : Submodule.Quotient.mk x ∈ (t.quotientAdConnection δ ha).ker) (j : ν) :
    t.algebroidFiberEquiv δ' (ExtendScalars.map_sub_one_tmul_mem_baseChange σ ha) hκ hκb p
        ⟨_, t.mk_map_mem_ker_quotientAdConnection ha σ hσ hx⟩ j =
      σ (t.algebroidFiberEquiv δ ha hκ hκb p ⟨_, hx⟩ j) := by
  rw [algebroidFiberEquiv_mk, algebroidFiberEquiv_mk,
    ← LinearMap.BilinForm.baseChange_rTensor_rTensor, ExtendScalars.map_lieHomId_eq_rTensor]
  simp

end Fibre

end IsSl2Triple
