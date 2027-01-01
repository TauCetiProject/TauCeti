/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Action
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Integral points of a Hopf algebra

Let `O` be a commutative semiring with an algebra map to a commutative semiring `K`, and let `A`
be a Hopf `O`-algebra. The integral points of `A` are the image of `Hom_O(A, O)` in the points
`Hom_K(K ⊗[O] A, K)` of the base change `K ⊗[O] A` under base change of points along `O → K`.
When `O → K` is injective (`FaithfulSMul O K`), a point `g` of `K ⊗[O] A` is integral exactly when
its values `g (1 ⊗ a)` lie in the image of `O`.

More generally, let `A` be a bialgebra over `O` whose base change is identified with a bialgebra `H`
over `K` by `e : K ⊗[O] A ≃ H`, and let `B` be an `O`-subalgebra of a commutative `K`-algebra `L`.
The points of `A` with values in `B` map injectively to the points of `H` with values in `L`, and a
point of `H` comes from `B` exactly when its values on the image of `A`, or only of generators of
`A`, lie in `B`. For a model over the `S`-integers of a Dedekind domain and `B` the ring of
integers of a completion outside `S`, these are the local integral points of the model.

## Main declarations

* `TauCeti.IntegralModel.integralPoints`: the integral points of a Hopf `O`-algebra, as a subgroup
  of the points of its base change to `K`.
* `TauCeti.IntegralModel.mem_integralPoints_iff_exists`,
  `TauCeti.IntegralModel.pointsBaseChange_mem_integralPoints`: the integral points are the base
  changes of the points of `A`.
* `TauCeti.IntegralModel.integralPoints_le_comap`: integral points are contravariant along Hopf
  maps.
* `TauCeti.IntegralModel.mem_integralPoints_iff`: the membership criterion when `O → K` is
  injective.
* `TauCeti.IntegralModel.pointsMap`: for a bialgebra `A` over `O` with an identification
  `K ⊗[O] A ≃ H`, the injective map `Hom_O(A, B) → Hom_K(H, L)` from the points of `A` with values
  in an `O`-subalgebra `B` of a `K`-algebra `L` to the points of `H` with values in `L`.
* `BialgEquiv.mapDomain_pointsMap`: this map is natural in the model.
* `TauCeti.IntegralModel.mem_mrange_pointsMap_iff`,
  `TauCeti.IntegralModel.mem_mrange_pointsMap_iff_of_adjoin_eq_top`: its image consists of the
  points with values in `B` on the image of `A`, equivalently on the image of generators of `A`.
* `TauCeti.IntegralModel.integralPoints_eq_range_pointsMap_bot`: when `O → K` is injective, the
  integral points are the points with values in the image of `O` in `K`.
* `TauCeti.IntegralModel.exists_mapValue_ofId_eq_of_mapValue_eq`: over a valuation ring `O` with
  fraction field `K`, a `K`-point that is integral over a local ring dominating `O` is an `O`-point.
* `TauCeti.IntegralModel.exists_forall_smul_mul_apply_mem_range`,
  `TauCeti.IntegralModel.exists_forall_smul_mapValue_mul_mul_mapValue_apply_mem_range`: functions
  have bounded denominators on a product of two sets on which they have bounded denominators, in
  particular on a double coset of the `O`-points.
-/

public section

open TensorProduct WithConv
open scoped nonZeroDivisors Pointwise

namespace TauCeti.IntegralModel

section IntegralPoints

variable (O K A : Type*) [CommSemiring O] [CommSemiring K] [Algebra O K] [Semiring A]
  [_root_.HopfAlgebra O A]

/-- The integral points of a Hopf `O`-algebra `A`, as a subgroup of the points
`Hom_K(K ⊗[O] A, K)` of its base change to `K`: the image of `Hom_O(A, O)` under base change of
points along `O → K` (`AlgHom.pointsBaseChange`). -/
noncomputable def integralPoints : Subgroup (WithConv (K ⊗[O] A →ₐ[K] K)) :=
  (AlgHom.pointsBaseChange (k := O) (A := A) K).range

/-- Unfolding lemma for `IntegralModel.integralPoints`. -/
theorem integralPoints_def :
    integralPoints O K A = (AlgHom.pointsBaseChange (k := O) (A := A) K).range :=
  (rfl)

variable {O K A}

/-- A point of the base change `K ⊗[O] A` is integral exactly when it is the base change of a
point of `A`. -/
theorem mem_integralPoints_iff_exists {g : WithConv (K ⊗[O] A →ₐ[K] K)} :
    g ∈ integralPoints O K A ↔
      ∃ f : WithConv (A →ₐ[O] O), AlgHom.pointsBaseChange (k := O) (A := A) K f = g := by
  rw [integralPoints_def, MonoidHom.mem_range]

/-- The base change of a point of `A` is an integral point. -/
@[simp]
theorem pointsBaseChange_mem_integralPoints (f : WithConv (A →ₐ[O] O)) :
    AlgHom.pointsBaseChange (k := O) (A := A) K f ∈ integralPoints O K A :=
  ⟨f, rfl⟩

/-- Integral points are contravariant in the Hopf algebra: a Hopf map `φ : A → A'` sends the
integral points of `A'` to integral points of `A` by precomposition with its scalar extension. -/
theorem integralPoints_le_comap {A' : Type*} [Semiring A'] [_root_.HopfAlgebra O A']
    (φ : A →ₐc[O] A') :
    integralPoints O K A' ≤ (integralPoints O K A).comap
      (BialgHom.mapDomain (A := K)
        (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K) φ)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨BialgHom.mapDomain φ x, (BialgHom.mapDomain_pointsBaseChange K φ x).symm⟩

end IntegralPoints

/-- When `O → K` is injective, a point of the base change `K ⊗[O] A` is integral exactly when its
values on `1 ⊗ a` lie in the image of `O` for every `a ∈ A`. -/
theorem mem_integralPoints_iff {O K : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K]
    [FaithfulSMul O K] (A : Type*) [Semiring A] [_root_.HopfAlgebra O A]
    (g : WithConv (K ⊗[O] A →ₐ[K] K)) :
    g ∈ integralPoints O K A ↔ ∀ a : A, g (1 ⊗ₜ[O] a) ∈ (algebraMap O K).rangeS := by
  -- Transport `g` along the base-change point equivalence to a `K`-valued point of `A`.
  rw [integralPoints_def, AlgHom.pointsBaseChange_def, MonoidHom.range_comp,
    Subgroup.mem_map_equiv, MonoidHom.mem_range, ← MonoidHom.mem_mrange]
  -- Descend the coefficients of that point along the injective map `O → K`.
  rw [AlgHom.mem_mrange_mapValue_iff (FaithfulSMul.algebraMap_injective O K)]
  simp [Algebra.mem_bot]

section ModelPoints

variable {O K A H L : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K] [Semiring A]
  [_root_.Bialgebra O A] [Semiring H] [_root_.Bialgebra K H] [CommSemiring L] [Algebra K L]
  [Algebra O L] [IsScalarTower O K L]

/-- The points of an integral model with values in a subalgebra, as points of the generic fibre.
Let `A` be a bialgebra over `O`, the coordinate ring of `𝒢 = Spec A`, whose base change is
identified by `e : K ⊗[O] A ≃ₐc[K] H` with the bialgebra `H` over `K` of `G = Spec H`, and let `B`
be an `O`-subalgebra of a commutative `K`-algebra `L`. A point `x ∈ 𝒢(B) = Hom_O(A, B)` gives the
point of `G(L) = Hom_K(H, L)` sending `e (s ⊗ a)` to `s • x a`. This is a monoid homomorphism for
convolution, injective by `IntegralModel.pointsMap_injective`; its image consists of the points of
`G` with values in `B` on the image of `A` (`IntegralModel.mem_mrange_pointsMap_iff`). -/
noncomputable def pointsMap (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L) :
    WithConv (A →ₐ[O] B) →* WithConv (H →ₐ[K] L) :=
  (e.restrictPointsMulEquiv L).symm.toMonoidHom.comp (AlgHom.mapValue B.val)

/-- A point of the model, mapped to the generic fibre, takes the value `x a` at the image of
`1 ⊗ a`. -/
@[simp]
theorem pointsMap_apply_one_tmul (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L)
    (x : WithConv (A →ₐ[O] B)) (a : A) :
    pointsMap e B x (e (1 ⊗ₜ[O] a)) = x.ofConv a := by
  simp [pointsMap]

/-- The points of an integral model with values in a subalgebra `B` of `L` map injectively to
the points of its generic fibre with values in `L`. -/
theorem pointsMap_injective (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L) :
    Function.Injective (pointsMap e B) :=
  (e.restrictPointsMulEquiv L).symm.injective.comp (AlgHom.mapValue_injective Subtype.val_injective)

/-- The map from the points of an integral model to the points of its generic fibre is natural: if a
homomorphism `F` of coordinate rings of models induces `φ` on the generic fibres, then composing an
integral point with `F` corresponds to composing its generic fibre with `φ`. -/
theorem _root_.BialgEquiv.mapDomain_pointsMap {A' H' : Type*} [Semiring A']
    [_root_.Bialgebra O A'] [Semiring H'] [_root_.Bialgebra K H'] (e : K ⊗[O] A ≃ₐc[K] H)
    (e' : K ⊗[O] A' ≃ₐc[K] H') (B : Subalgebra O L)
    {φ : H' →ₐc[K] H} {F : A' →ₐc[O] A} (hF : ∀ a, e (1 ⊗ₜ[O] F a) = φ (e' (1 ⊗ₜ[O] a)))
    (x : WithConv (A →ₐ[O] B)) :
    BialgHom.mapDomain φ (pointsMap e B x) = pointsMap e' B (BialgHom.mapDomain F x) := by
  refine (e'.restrictPointsMulEquiv L).injective <| WithConv.ofConv_injective <|
    AlgHom.ext fun a ↦ ?_
  simp [← hF]

/-- A point `g` of the generic fibre comes from a point of the model with values in `B` exactly
when its values on the image of a generating family of the coordinate ring `A` lie in `B`. -/
theorem mem_mrange_pointsMap_iff_of_adjoin_eq_top (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L)
    {s : Set A} (hs : Algebra.adjoin O s = ⊤) {g : WithConv (H →ₐ[K] L)} :
    g ∈ MonoidHom.mrange (pointsMap e B) ↔ ∀ a ∈ s, g (e (1 ⊗ₜ[O] a)) ∈ B := by
  rw [pointsMap, MonoidHom.mrange_comp, Submonoid.mem_map_equiv, MulEquiv.symm_symm,
    MonoidHom.mem_mrange', AlgHom.range_mapValue, Set.mem_preimage,
    AlgHom.range_comp_left_eq_of_adjoin_eq_top B.val Subtype.val_injective
      (a := ((↑) : s → A)) (by simpa using hs)]
  simp

/-- A point `g` of the generic fibre comes from a point of the model with values in `B` exactly
when its values on the image of the coordinate ring `A` of the model lie in `B`. -/
theorem mem_mrange_pointsMap_iff (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L)
    {g : WithConv (H →ₐ[K] L)} :
    g ∈ MonoidHom.mrange (pointsMap e B) ↔ ∀ a : A, g (e (1 ⊗ₜ[O] a)) ∈ B := by
  simpa using mem_mrange_pointsMap_iff_of_adjoin_eq_top e B (Algebra.adjoin_univ O A)

end ModelPoints

/-- When `O → K` is injective, the integral points of `A` are its points with values in the image of
`O` in `K`. -/
theorem integralPoints_eq_range_pointsMap_bot {O K : Type*} [CommSemiring O] [CommSemiring K]
    [Algebra O K] [FaithfulSMul O K] (A : Type*) [Semiring A] [_root_.HopfAlgebra O A] :
    integralPoints O K A = (pointsMap (.refl K (K ⊗[O] A)) (⊥ : Subalgebra O K)).range := by
  ext g
  rw [mem_integralPoints_iff, MonoidHom.mem_range, ← MonoidHom.mem_mrange, mem_mrange_pointsMap_iff]
  simp [Algebra.mem_bot]

/-- Let `O` be a valuation ring with fraction field `K`, let `S` be a local ring that dominates `O`,
and let `S` and `K` map to a common ring `L`, with `S → L` injective. A `K`-valued point whose image
in the `L`-valued points comes from an `S`-valued point comes from an `O`-valued point. -/
theorem exists_mapValue_ofId_eq_of_mapValue_eq {O S K L A : Type*} [CommRing O] [IsDomain O]
    [_root_.ValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing S]
    [Algebra O S] [IsLocalHom (algebraMap O S)] [CommRing L] [Algebra S L] [FaithfulSMul S L]
    [Algebra K L] [Algebra O L] [IsScalarTower O S L] [IsScalarTower O K L] [Semiring A]
    [Bialgebra O A] {x : WithConv (A →ₐ[O] K)} {y : WithConv (A →ₐ[O] S)}
    (h : AlgHom.mapValue (IsScalarTower.toAlgHom O S L) y =
      AlgHom.mapValue (IsScalarTower.toAlgHom O K L) x) :
    ∃ w : WithConv (A →ₐ[O] O), AlgHom.mapValue (Algebra.ofId O K) w = x := by
  refine MonoidHom.mem_mrange.mp ((AlgHom.mem_mrange_mapValue_iff (φ := Algebra.ofId O K)
    (IsFractionRing.injective O K)).mpr fun a ↦ ?_)
  refine ValuationRing.isInteger_of_isInteger_algebraMap (S := S) (L := L)
    (FaithfulSMul.algebraMap_injective S L) ?_ ⟨y.ofConv a, ?_⟩
  · rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  · simpa using congrArg (fun x : WithConv (A →ₐ[O] L) ↦ x.ofConv a) h

section BoundedDenominators

variable {O K A : Type*} [CommRing O] [CommRing K] [Algebra O K] [Semiring A] [Bialgebra O A]

/-- If every function has bounded denominators in a submonoid `M` of `O` on two sets `X` and `Y` of
`K`-valued points, then every function has bounded denominators in `M` on the products `x y`. -/
theorem exists_forall_smul_mul_apply_mem_range {M : Submonoid O}
    {X Y : Set (WithConv (A →ₐ[O] K))}
    (hX : ∀ a, ∃ d ∈ M, ∀ x ∈ X, d • x.ofConv a ∈ (algebraMap O K).range)
    (hY : ∀ a, ∃ d ∈ M, ∀ y ∈ Y, d • y.ofConv a ∈ (algebraMap O K).range) (a : A) :
    ∃ d ∈ M, ∀ x ∈ X, ∀ y ∈ Y, d • (x * y).ofConv a ∈ (algebraMap O K).range := by
  simp only [AlgHom.convMul_apply]
  induction (Coalgebra.comul a : A ⊗[O] A) using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨d, hd, hdX⟩ := hX a
    obtain ⟨e, he, heY⟩ := hY b
    refine ⟨d * e, mul_mem hd he, fun x hx y hy ↦ ?_⟩
    simpa only [Algebra.TensorProduct.lift_tmul, smul_mul_smul_comm] using
      mul_mem (hdX x hx) (heY y hy)
  | add s t hs ht =>
    obtain ⟨d, hd, hds⟩ := hs
    obtain ⟨e, he, het⟩ := ht
    refine ⟨d * e, mul_mem hd he, fun x hx y hy ↦ ?_⟩
    rw [map_add, smul_add, mul_smul, mul_smul, smul_comm d e, Algebra.smul_def e,
      Algebra.smul_def d (e • _)]
    exact add_mem (mul_mem ⟨e, rfl⟩ (hds x hx y hy)) (mul_mem ⟨d, rfl⟩ (het x hx y hy))

/-- **Functions have bounded denominators on double cosets of the integral points.** Let `K` be the
total ring of fractions of `O`, let `g` be a `K`-valued point and `a` a function. There is a
nonzerodivisor `d` of `O` such that `d a(x g y) ∈ O` for all `O`-valued points `x` and `y`. -/
theorem exists_forall_smul_mapValue_mul_mul_mapValue_apply_mem_range [IsFractionRing O K]
    (g : WithConv (A →ₐ[O] K)) (a : A) :
    ∃ d ∈ O⁰, ∀ x y : WithConv (A →ₐ[O] O),
      d • (AlgHom.mapValue (Algebra.ofId O K) x * g *
        AlgHom.mapValue (Algebra.ofId O K) y).ofConv a ∈ (algebraMap O K).range := by
  let X : Set (WithConv (A →ₐ[O] K)) := Set.range (AlgHom.mapValue (Algebra.ofId O K))
  have hX (a : A) : ∃ d ∈ O⁰, ∀ x ∈ X, d • x.ofConv a ∈ (algebraMap O K).range :=
    ⟨1, one_mem _, by rintro _ ⟨x, rfl⟩; exact ⟨x.ofConv a, by simp⟩⟩
  have hXg (a : A) : ∃ d ∈ O⁰, ∀ x ∈ X * {g}, d • x.ofConv a ∈ (algebraMap O K).range := by
    obtain ⟨d, hd, h⟩ := exists_forall_smul_mul_apply_mem_range (Y := {g}) hX (fun b ↦ by
      obtain ⟨d, r, hr⟩ := IsLocalization.exists_integer_multiple O⁰ (g.ofConv b)
      exact ⟨d, d.property, by rintro _ rfl; exact ⟨r, hr⟩⟩) a
    exact ⟨d, hd, by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy⟩
  obtain ⟨d, hd, h⟩ := exists_forall_smul_mul_apply_mem_range hXg hX a
  exact ⟨d, hd, fun x y ↦ h _ (Set.mul_mem_mul ⟨x, rfl⟩ rfl) _ ⟨y, rfl⟩⟩

end BoundedDenominators

end TauCeti.IntegralModel
