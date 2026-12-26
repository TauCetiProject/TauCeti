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
import TauCeti.LinearAlgebra.TensorProduct.Quotient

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
* `TauCeti.Bialgebra.ad_pow_apply_mem_congruenceTangent`: the `n`-fold bracket by a congruence
  tangent vector of level `I` takes tangent vectors of level `J` to tangent vectors of level
  `I ^ n * J`.
* `TauCeti.Bialgebra.mem_congruenceTangent_span_singleton_iff`: the tangent vectors of a principal
  level `(b)`, with `b` a nonzerodivisor, are the multiples of `b`.
* `TauCeti.Bialgebra.mapValue_eq_zero_iff_mem_congruenceTangent`: a change of coefficients kills
  exactly the tangent vectors whose level is its kernel.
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

/-- If multiplication by `b` is injective, the tangent vectors of level `(b)` are the multiples of
`b`. -/
theorem mem_congruenceTangent_span_singleton_iff {b : B} (hb : IsLeftRegular b)
    {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ congruenceTangent k H (Ideal.span {b}) ↔ ∃ e, b • e = d := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · choose f hf using fun h ↦ Ideal.mem_span_singleton'.1 (hd h)
    have hinj {x y : B} (h : x * b = y * b) : x = y := hb (by simpa only [mul_comm b] using h)
    let F : H →ₗ[k] B :=
      { toFun := f
        map_add' x y := hinj (by simp only [add_mul, hf, map_add])
        map_smul' r x := hinj (by
          rw [hf, d.map_smul, map_smul, RingHom.id_apply, smul_mul_assoc, hf]) }
    have hF (h : H) : CounitAlgebra.algEquivSelf k H B ((CounitAlgebra.algEquivSelf k H B).symm
        (F h)) * b = CounitAlgebra.algEquivSelf k H B (d h) := by
      rw [AlgEquiv.apply_symm_apply]
      exact hf h
    refine ⟨Derivation.mk' ((CounitAlgebra.algEquivSelf k H B).symm.toLinearMap ∘ₗ F)
      fun x y ↦ (CounitAlgebra.algEquivSelf k H B).injective (hinj ?_), Derivation.ext fun h ↦
        (CounitAlgebra.algEquivSelf k H B).injective ?_⟩
    · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_add, add_mul, hF,
        CounitAlgebra.algEquivSelf_smul, mul_assoc, d.leibniz]
    · rw [algEquivSelf_derivation_smul_apply, mul_comm]
      exact hF h
  · rintro ⟨e, rfl⟩ h
    rw [algEquivSelf_derivation_smul_apply]
    exact Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩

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

/-- A tangent vector is killed by a change of coefficients `φ` exactly when it has level `ker φ`. -/
theorem mapValue_eq_zero_iff_mem_congruenceTangent {C : Type*} [CommRing C] [Algebra k C]
    (φ : B →ₐ[k] C) {d : Derivation k H (CounitAlgebra k H B)} :
    Derivation.mapValue φ d = 0 ↔ d ∈ congruenceTangent k H (RingHom.ker (φ : B →+* C)) := by
  simp only [mem_congruenceTangent_iff, RingHom.mem_ker, RingHom.coe_coe,
    ← CounitAlgebra.algEquivSelf_map, ← Derivation.mapValue_apply, Derivation.ext_iff, zero_apply,
    EmbeddingLike.map_eq_zero_iff]

/-- The congruence tangent vectors of level `I` are those which vanish modulo `I`. -/
theorem mem_congruenceTangent_iff_mapValue_eq_zero {I : Ideal B}
    {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ congruenceTangent k H I ↔ Derivation.mapValue (Ideal.Quotient.mkₐ k I) d = 0 := by
  rw [mapValue_eq_zero_iff_mem_congruenceTangent, Ideal.Quotient.mkₐ_ker]

/-- **Congruence tangent vectors in coordinates.** The identification of `B ⊗ 𝔤` with `Lie(G)(B)`
carries `J • (B ⊗ 𝔤)` onto the tangent vectors with values in `J`. -/
theorem tangentScalarExtensionEquiv_mem_congruenceTangent_iff
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    {J : Ideal B} {u : B ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)} :
    Derivation.tangentScalarExtensionEquiv u ∈ congruenceTangent k H J ↔
      u ∈ J • (⊤ : Submodule B (B ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H))) := by
  -- Both sides say that the image of `u` in `(B ⧸ J) ⊗ 𝔤` vanishes.
  rw [mem_congruenceTangent_iff_mapValue_eq_zero, Derivation.mapValue_tangentScalarExtensionEquiv,
    LinearEquiv.map_eq_zero_iff, ← Ideal.quotSMulTopBaseChangeEquiv_mk, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero]

/-- Modulo an ideal containing `I ^ n`, a tangent vector of level `I` is `ad`-nilpotent of
order `n`. -/
theorem ad_mapValue_mkₐ_pow_eq_zero {I J : Ideal B} {n : ℕ} (hIJ : I ^ n ≤ J)
    {d : Derivation k H (CounitAlgebra k H B)} (hd : d ∈ congruenceTangent k H I) :
    LieAlgebra.ad k _ (Derivation.mapValue (Ideal.Quotient.mkₐ k J) d) ^ n = 0 := by
  refine LinearMap.ext fun e ↦ ?_
  have hd' : Derivation.mapValue (Ideal.Quotient.mkₐ k J) d ∈
      congruenceTangent k H (I.map (Ideal.Quotient.mk J)) :=
    mapValue_mem_congruenceTangent _ (fun _ hx ↦ Ideal.mem_map_of_mem _ hx) hd
  have h := ad_pow_apply_mem_congruenceTangent (J := ⊤) (e := e) hd' (by simp) n
  have h0 : I.map (Ideal.Quotient.mk J) ^ n = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_mk_eq_bot_of_le hIJ]
  rwa [Ideal.mul_top, h0, congruenceTangent_bot, LieSubmodule.mem_bot] at h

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
