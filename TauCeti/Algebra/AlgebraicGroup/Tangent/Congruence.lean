/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Naturality
public import TauCeti.Algebra.Lie.Filtration.Basic
public import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
import TauCeti.Algebra.Coalgebra.Convolution.Ideal

/-!
# Congruence tangent vectors

Let `H` be a commutative bialgebra over `k`, the coordinate ring of an affine monoid `G`, and let
`I` be an ideal of a commutative `k`-algebra `B`. The **congruence tangent vectors** of level `I`
are the tangent vectors at the identity with values in `I`
(`TauCeti.Bialgebra.congruenceTangent k H I`), the kernel of `Lie(G)(B) → Lie(G)(B ⧸ I)`. They form
a Lie ideal over `B`, increase with the level, and are carried along changes of coefficients that
carry one level into the other.

Brackets multiply levels: the bracket of tangent vectors of levels `I` and `J` has level `I * J`
(`TauCeti.Bialgebra.lie_mem_congruenceTangent_mul`). So the levels `I ^ n` filter the Lie algebra of
level `I`, its lower central series descends at least as fast, and its quotient by the tangent
vectors of a level `J` containing a power of `I` is nilpotent. When `B` is a `ℚ`-algebra, these Lie
algebras are also Lie algebras over `ℚ`, by the scoped instances of this file.

For `B = R⟦t⟧` and `I = (t ^ N)` they are the tangent vectors `t ^ N 𝔤_R⟦t⟧` of the congruence
subgroup `K_N` of the positive loop group.

## Main definitions

* `TauCeti.Bialgebra.congruenceTangent k H I`: the tangent vectors with values in the ideal `I`.
* `TauCeti.Bialgebra.congruenceTangentFiltration k H I`: the filtration by the levels `I ^ n`.
* `TauCeti.Bialgebra.congruenceTangentMap`: the homomorphism of rational Lie algebras induced by a
  change of coefficients.

## Main results

* `TauCeti.Bialgebra.tangentScalarExtensionEquiv_mem_congruenceTangent_iff`: in the coordinates
  `B ⊗ 𝔤`, the congruence tangent vectors of level `I` are `I • (B ⊗ 𝔤)`.
* `TauCeti.Bialgebra.isNilpotent_ad_of_mem_congruenceTangent`: tangent vectors with values in a
  nilpotent ideal are `ad`-nilpotent.
* `TauCeti.Bialgebra.isNilpotent_congruenceTangent` and
  `TauCeti.Bialgebra.isNilpotent_congruenceTangent_quotient`: the congruence tangent vectors of a
  nilpotent level, and the quotients by a level containing a power of `I`, are nilpotent.
-/

public section

open WithConv TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

namespace Bialgebra

variable (k H : Type*) {B : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing B]
  [Algebra k B]

variable {k H} in
/-- A bracket of tangent vectors with values in `I` and in `J` has values in `I * J`. -/
private theorem algEquivSelf_bracket_mem_mul {I J : Ideal B}
    {d e : Derivation k H (CounitAlgebra k H B)}
    (hd : ∀ h, CounitAlgebra.algEquivSelf k H B (d h) ∈ I)
    (he : ∀ h, CounitAlgebra.algEquivSelf k H B (e h) ∈ J) (h : H) :
    CounitAlgebra.algEquivSelf k H B (⁅d, e⁆ h) ∈ I * J := by
  -- The bracket is the commutator of the convolution elements, whose products are sums of products
  -- of a value in `I` and a value in `J`.
  simp only [← Derivation.ofConv_toConvLieHom_apply] at hd he ⊢
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, ofConv_sub, LinearMap.sub_apply]
  exact (I * J).sub_mem (LinearMap.convMul_apply_mem_ideal_mul hd he h)
    (mul_comm I J ▸ LinearMap.convMul_apply_mem_ideal_mul he hd h)

/-- **The congruence tangent vectors of level `I`**: the tangent vectors at the identity with values
in the ideal `I` of `B`, the kernel of `Lie(G)(B) → Lie(G)(B ⧸ I)`. They form a Lie ideal. -/
def congruenceTangent (I : Ideal B) : LieIdeal B (Derivation k H (CounitAlgebra k H B)) where
  carrier := {d | ∀ h, CounitAlgebra.algEquivSelf k H B (d h) ∈ I}
  add_mem' {d d'} hd hd' h := by
    rw [add_apply, map_add]
    exact I.add_mem (hd h) (hd' h)
  zero_mem' h := by rw [zero_apply, map_zero]; exact I.zero_mem
  smul_mem' b d hd h := by
    rw [algEquivSelf_derivation_smul_apply]
    exact I.mul_mem_left b (hd h)
  lie_mem {_ _} he h := by
    rw [← I.top_mul]
    exact algEquivSelf_bracket_mem_mul (fun _ => Submodule.mem_top) he h

variable {k H}

@[simp]
theorem mem_congruenceTangent_iff {I : Ideal B} {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ congruenceTangent k H I ↔ ∀ h, CounitAlgebra.algEquivSelf k H B (d h) ∈ I :=
  Iff.rfl

/-- A tangent vector is a congruence tangent vector of level `I` exactly when its convolution
element `algEquivSelf ∘ d : H → B` has values in `I`. -/
theorem mem_congruenceTangent_iff_toConv {I : Ideal B}
    {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ congruenceTangent k H I ↔
      ∀ h, (WithConv.toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (d : H →ₗ[k] CounitAlgebra k H B))).ofConv h ∈ I := by
  simp only [mem_congruenceTangent_iff, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    Derivation.coeFn_coe]

/-- The congruence tangent vectors increase with the level. -/
theorem congruenceTangent_mono {I J : Ideal B} (hIJ : I ≤ J) :
    congruenceTangent k H I ≤ congruenceTangent k H J :=
  fun _ hd h => hIJ (hd h)

/-- Every tangent vector has level `⊤`. -/
@[simp]
theorem congruenceTangent_top : congruenceTangent k H (⊤ : Ideal B) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Submodule.mem_top

/-- Only the zero tangent vector has level `⊥`. -/
@[simp]
theorem congruenceTangent_bot : congruenceTangent k H (⊥ : Ideal B) = ⊥ :=
  eq_bot_iff.2 fun d hd => (LieSubmodule.mem_bot d).2 <| Derivation.ext fun h =>
    (CounitAlgebra.algEquivSelf k H B).injective <| by
      rw [Ideal.mem_bot.1 (mem_congruenceTangent_iff.1 hd h), zero_apply, map_zero]

/-- **Brackets multiply levels**: the bracket of tangent vectors of levels `I` and `J` has level
`I * J`. -/
theorem lie_mem_congruenceTangent_mul {I J : Ideal B}
    {d e : Derivation k H (CounitAlgebra k H B)} (hd : d ∈ congruenceTangent k H I)
    (he : e ∈ congruenceTangent k H J) : ⁅d, e⁆ ∈ congruenceTangent k H (I * J) :=
  algEquivSelf_bracket_mem_mul hd he

/-- **Iterated brackets multiply levels**: for `d` of level `I` and `e` of level `J`, the tangent
vector `(ad d)ⁿ e` has level `I ^ n * J`. -/
theorem ad_pow_apply_mem_congruenceTangent {I J : Ideal B}
    {d e : Derivation k H (CounitAlgebra k H B)} (hd : d ∈ congruenceTangent k H I)
    (he : e ∈ congruenceTangent k H J) (n : ℕ) :
    (LieAlgebra.ad k _ d ^ n) e ∈ congruenceTangent k H (I ^ n * J) := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ' I, mul_assoc, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    exact lie_mem_congruenceTangent_mul hd ih

/-- Tangent vectors with values in a nilpotent ideal are `ad`-nilpotent. -/
theorem isNilpotent_ad_of_mem_congruenceTangent {I : Ideal B} (hI : IsNilpotent I)
    {d : Derivation k H (CounitAlgebra k H B)} (hd : d ∈ congruenceTangent k H I) :
    IsNilpotent (LieAlgebra.ad k _ d) := by
  obtain ⟨n, hn⟩ := hI
  refine ⟨n, LinearMap.ext fun e ↦ ?_⟩
  simpa [hn] using ad_pow_apply_mem_congruenceTangent (J := ⊤) hd (by simp) n

/-- **Congruence tangent vectors in coordinates.** The identification of `B ⊗ 𝔤` with `Lie(G)(B)`
carries `J • (B ⊗ 𝔤)` onto the tangent vectors with values in `J`. -/
theorem tangentScalarExtensionEquiv_mem_congruenceTangent_iff
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    {J : Ideal B} {u : B ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)} :
    Derivation.tangentScalarExtensionEquiv u ∈ congruenceTangent k H J ↔
      u ∈ J • (⊤ : Submodule B (B ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H))) := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · -- The image of `u` in `(B ⧸ J) ⊗ 𝔤` vanishes, so `u` comes from `J ⊗ 𝔤`.
    have h0 : Derivation.mapValue (Ideal.Quotient.mkₐ k J)
        (Derivation.tangentScalarExtensionEquiv u) = 0 := by
      ext h
      apply (CounitAlgebra.algEquivSelf k H (B ⧸ J)).injective
      rw [Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map, zero_apply, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_congruenceTangent_iff.1 hu h)
    rw [Derivation.mapValue_tangentScalarExtensionEquiv, LinearEquiv.map_eq_zero_iff] at h0
    obtain ⟨v, rfl⟩ := (rTensor_exact _ (LinearMap.exact_subtype_mkQ (J.restrictScalars k))
      (Submodule.mkQ_surjective _) u).1 h0
    clear hu h0
    induction v with
    | add v w hv hw => rw [map_add]; exact add_mem hv hw
    | tmul j x =>
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, ← mul_one (j : B), ← smul_eq_mul,
        ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem_smul j.property Submodule.mem_top
  · induction hu using Submodule.smul_induction_on' with
    | smul j hj x _ =>
      rw [_root_.map_smul, mem_congruenceTangent_iff]
      exact fun h ↦ by
        rw [algEquivSelf_derivation_smul_apply]
        exact J.mul_mem_right _ hj
    | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

variable (k H) in
/-- The filtration of the congruence tangent vectors of level `I` by the levels `I ^ n`. -/
noncomputable def congruenceTangentFiltration (I : Ideal B) :
    LieFiltration ℕ B (congruenceTangent k H I) where
  layer n := ((congruenceTangent k H (I ^ n)).comap (congruenceTangent k H I).incl).toSubmodule
  antitone _ _ hmn _ hd := by
    rw [LieSubmodule.mem_toSubmodule, LieIdeal.mem_comap, LieIdeal.incl_apply] at hd ⊢
    exact congruenceTangent_mono (Ideal.pow_le_pow_right hmn) hd
  lie_mem hd he := by
    rw [LieSubmodule.mem_toSubmodule, LieIdeal.mem_comap, LieIdeal.incl_apply] at hd he ⊢
    rw [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, pow_add]
    exact lie_mem_congruenceTangent_mul hd he

/-- A congruence tangent vector `d` of level `I` lies in the `n`-th layer exactly when it has level
`I ^ n`. -/
@[simp]
theorem mem_layer_congruenceTangentFiltration_iff {I : Ideal B} {n : ℕ}
    {d : congruenceTangent k H I} :
    d ∈ (congruenceTangentFiltration k H I).layer n ↔
      (d : Derivation k H (CounitAlgebra k H B)) ∈ congruenceTangent k H (I ^ n) :=
  Iff.rfl

/-- The first layer of the filtration by the levels `I ^ n` is everything. -/
@[simp]
theorem layer_one_congruenceTangentFiltration (I : Ideal B) :
    (congruenceTangentFiltration k H I).layer 1 = ⊤ :=
  eq_top_iff.2 fun d _ => mem_layer_congruenceTangentFiltration_iff.2 (by
    rw [pow_one]
    exact d.property)

/-- The `n`-th term of the lower central series of the congruence tangent vectors of level `I`
consists of tangent vectors of level `I ^ (n + 1)`. -/
theorem coe_mem_congruenceTangent_pow_of_mem_lowerCentralSeries {K : Type*} [CommRing K]
    {I : Ideal B} [LieAlgebra K (congruenceTangent k H I)] {n : ℕ} {d : congruenceTangent k H I}
    (hd : d ∈ LieModule.lowerCentralSeries K (congruenceTangent k H I)
      (congruenceTangent k H I) n) :
    (d : Derivation k H (CounitAlgebra k H B)) ∈ congruenceTangent k H (I ^ (n + 1)) := by
  -- The terms of the lower central series do not depend on the ring of scalars.
  rw [← SetLike.mem_coe, LieModule.coe_lowerCentralSeries_eq_int,
    ← LieModule.coe_lowerCentralSeries_eq_int B] at hd
  exact mem_layer_congruenceTangentFiltration_iff.1 <|
    (congruenceTangentFiltration k H I).lowerCentral_layer_le
      (layer_one_congruenceTangentFiltration I) (n + 1) <| by
        rwa [LieFiltration.lowerCentral_layer_eq_toSubmodule, Nat.add_sub_cancel]

/-- If `I ^ n ≤ J`, the congruence tangent vectors of level `I` modulo those of level `J` form a
Lie algebra of nilpotency class at most `n`, over any ring of scalars. -/
theorem lowerCentralSeries_congruenceTangent_quotient_eq_bot {K : Type*} [CommRing K]
    {I J : Ideal B} {n : ℕ} (h : I ^ n ≤ J) [LieAlgebra K (congruenceTangent k H I ⧸
      (congruenceTangent k H J).comap (congruenceTangent k H I).incl)] :
    LieModule.lowerCentralSeries K (congruenceTangent k H I ⧸
      (congruenceTangent k H J).comap (congruenceTangent k H I).incl) (congruenceTangent k H I ⧸
        (congruenceTangent k H J).comap (congruenceTangent k H I).incl) n = ⊥ := by
  have hB : LieModule.lowerCentralSeries B (congruenceTangent k H I ⧸
      (congruenceTangent k H J).comap (congruenceTangent k H I).incl) (congruenceTangent k H I ⧸
        (congruenceTangent k H J).comap (congruenceTangent k H I).incl) n = ⊥ := by
    rw [← LieIdeal.lowerCentralSeries_map_eq n (LieIdeal.surjective_mkQ _),
      LieIdeal.map_eq_bot_iff, LieIdeal.mkQ_ker]
    refine fun d hd => LieIdeal.mem_comap.2 ?_
    rw [LieIdeal.incl_apply]
    exact congruenceTangent_mono ((Ideal.pow_le_pow_right n.le_succ).trans h)
      (coe_mem_congruenceTangent_pow_of_mem_lowerCentralSeries hd)
  -- The terms of the lower central series do not depend on the ring of scalars.
  refine (LieSubmodule.eq_bot_iff _).2 fun x hx => (LieSubmodule.eq_bot_iff _).1 hB x ?_
  rwa [← SetLike.mem_coe, LieModule.coe_lowerCentralSeries_eq_int,
    ← LieModule.coe_lowerCentralSeries_eq_int K]

/-- If `I ^ n ≤ J`, the congruence tangent vectors of level `I` modulo those of level `J` form a
nilpotent Lie algebra. -/
theorem isNilpotent_congruenceTangent_quotient {I J : Ideal B} {n : ℕ} (h : I ^ n ≤ J) :
    LieRing.IsNilpotent (congruenceTangent k H I ⧸
      (congruenceTangent k H J).comap (congruenceTangent k H I).incl) :=
  (LieModule.isNilpotent_iff B _ _).2 ⟨n, lowerCentralSeries_congruenceTangent_quotient_eq_bot h⟩

/-- The congruence tangent vectors of a nilpotent level form a nilpotent Lie algebra. -/
theorem isNilpotent_congruenceTangent {I : Ideal B} (hI : IsNilpotent I) :
    LieRing.IsNilpotent (congruenceTangent k H I) := by
  obtain ⟨n, hn⟩ := hI
  refine (congruenceTangentFiltration k H I).isNilpotent_of_layer_eq_bot
    (layer_one_congruenceTangentFiltration I) (s := n) (eq_bot_iff.2 fun d hd => ?_)
  rw [mem_layer_congruenceTangentFiltration_iff, pow_succ, hn, zero_mul, Ideal.zero_eq_bot,
    congruenceTangent_bot, LieSubmodule.mem_bot] at hd
  exact Subtype.ext hd

/-- For a `ℚ`-algebra `B`, the congruence tangent vectors of level `I` form a Lie algebra over
`ℚ`, by restriction of scalars from `B`. -/
noncomputable scoped instance instLieAlgebraRatCongruenceTangent [Algebra ℚ B] (I : Ideal B) :
    LieAlgebra ℚ (congruenceTangent k H I) :=
  ratLieAlgebra B _

/-- For a `ℚ`-algebra `B`, the quotients of the congruence tangent vectors of level `I` are Lie
algebras over `ℚ`, by restriction of scalars from `B`. -/
noncomputable scoped instance instLieAlgebraRatCongruenceTangentQuotient [Algebra ℚ B]
    (I : Ideal B) (J : LieIdeal B (congruenceTangent k H I)) :
    LieAlgebra ℚ (congruenceTangent k H I ⧸ J) :=
  ratLieAlgebra B _

/-- A change of coefficients `φ : B → C` carrying `I` into `J` carries the congruence tangent
vectors of level `I` to those of level `J`. -/
theorem mapValue_mem_congruenceTangent {C : Type*} [CommRing C] [Algebra k C] {I : Ideal B}
    {J : Ideal C} (φ : B →ₐ[k] C) (hIJ : I ≤ J.comap φ) {d : Derivation k H (CounitAlgebra k H B)}
    (hd : d ∈ congruenceTangent k H I) :
    Derivation.mapValue φ d ∈ congruenceTangent k H J := fun h => by
  rw [Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map]
  exact hIJ (hd h)

/-- The homomorphism of rational Lie algebras from the congruence tangent vectors of level `I` to
those of level `J` induced by a change of coefficients `φ : B → C` carrying `I` into `J`. -/
noncomputable def congruenceTangentMap {C : Type*} [CommRing C] [Algebra k C] [Algebra ℚ B]
    [Algebra ℚ C] {I : Ideal B} {J : Ideal C} (φ : B →ₐ[k] C) (hIJ : I ≤ J.comap φ) :
    congruenceTangent k H I →ₗ⁅ℚ⁆ congruenceTangent k H J where
  toLinearMap := AddMonoidHom.toRatLinearMap
    { toFun d := ⟨Derivation.mapValue φ d, mapValue_mem_congruenceTangent φ hIJ d.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' d e := Subtype.ext (map_add _ _ _) }
  map_lie' {d e} := by
    refine Subtype.ext ?_
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, AddMonoidHom.coe_toRatLinearMap,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket,
      Derivation.mapValue_lie]

/-- `congruenceTangentMap φ` changes the coefficients of a tangent vector along `φ`. -/
@[simp]
theorem coe_congruenceTangentMap_apply {C : Type*} [CommRing C] [Algebra k C] [Algebra ℚ B]
    [Algebra ℚ C] {I : Ideal B} {J : Ideal C} (φ : B →ₐ[k] C) (hIJ : I ≤ J.comap φ)
    (d : congruenceTangent k H I) :
    (congruenceTangentMap φ hIJ d : Derivation k H (CounitAlgebra k H C)) =
      Derivation.mapValue φ d :=
  (rfl)

end Bialgebra

end TauCeti
