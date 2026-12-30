/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# The Leibniz rule for covariant derivatives induced from a fibre product

Let `P` be a smooth principal `G`-bundle and `Q` a smooth principal `H`-bundle over `B`, and let
`f : P ×_B Q → R` be a smooth fibrewise map to a principal `K`-bundle, equivariant along a
homomorphism `μ : G × H →* K`. Let `C` be a connection form on `R`, and let `A` and `A'` be
one-forms on `P` and `Q` with values in the Lie algebras, such as connection forms, which are
*related by `f`*:

`f^* C = dμ ∘ (A, A')`,

where `(A, A')` is the product form (`TauCeti.PrincipalBundle.FiberProd.prodForm`). For
instance `C` is the pushforward of `(A, A')` along `f`
(`TauCeti.PrincipalBundle.pushforwardForm`).

Along a section `f(s, t)` of `R`, where `s` and `t` are local sections of `P` and `Q`, the local
potential of `C` is `dμ` of the pair of the local potentials of `A` and `A'`. So the two potentials
act separately
(`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk_fiberProd`):

`∇^C [f(s, t), u] = [f(s, t), du + (dμ (s^* A, 0))_F u + (dμ (0, t^* A'))_F u]`.

If `β : F₁ × F₂ → F₃` is a bilinear map of representations of `G`, `H` and `K` with
`β (g v) (h w) = μ (g, h) β(v, w)`, it induces fibrewise products
`Ψ([p, v], [q, w]) = [f(p, q), β(v, w)]`, and the three covariant derivatives satisfy the Leibniz
rule (`TauCeti.AssociatedBundle.covariantDerivative_apply_of_apply_mk_mk_eq_mk`)

`∇^C (Ψ(σ, τ)) = Ψ(∇^A σ, τ) + Ψ(σ, ∇^{A'} τ)`.

This is the connection `∇^A ⊗ 1 + 1 ⊗ ∇^{A'}` on a tensor product of associated bundles, read on
the bundle associated with `R`. The analogue for two bundles associated with one principal bundle,
whose structure group acts on both factors at once, is
`TauCeti.AssociatedBundle.covariantDerivative_bilinearMap`.

## Main results

* `TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk_fiberProd`: the local
  expression of `∇^C` along `f(s, t)`.
* `TauCeti.AssociatedBundle.covariantDerivative_apply_of_apply_mk_mk_eq_mk`: the Leibniz rule for
  the products induced by an equivariant bilinear map.
* `TauCeti.AssociatedBundle.covariantDerivative_apply_of_apply_mk_mk_mk_eq_mk`: the Leibniz rule
  for the products induced by an equivariant trilinear map, with two factors associated with `Q`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections) and Chapter III, §1 (covariant differentiation on
  associated bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti.ManifoldTotalSpace TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {B G H K : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [ContMDiffFiberBundle ∞ H Q IB IH]
  {R : B → Type*} [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle K R] [∀ b, MulAction Kᵐᵒᵖ (R b)] [PrincipalBundle K R]
  [ContMDiffFiberBundle ∞ K R IB IK]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  [DistribMulAction K F₃] [SMulCommClass K ℝ F₃] [ContinuousSMul K F₃]
  [ContMDiffSMul IK 𝓘(ℝ, F₃) 1 K F₃]
  {μ : G × H →* K} (hμ : MDifferentiableAt (IG.prod IH) IK μ 1)
  {f : ∀ b, FiberProd P Q b → R b}
  (hf : ContMDiff (IB.prod (IG.prod IH)) (IB.prod IK) ∞
    (fiberwiseMap (F := G × H) (F' := K) f))
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {C : SmoothForm (IB.prod IK) (ManifoldTotalSpace K R) EK 1}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] in
include hμ in
/-- **The induced connection along a pair of sections.** Let `f : P ×_B Q → R` be a smooth fibrewise
map and `C` a connection form on `R` with `f^* C = dμ ∘ (A, A')`. If near `x` a section `ρ` of
`R ×_K F₃` is `[f(s, t), u]`, with `s` and `t` sections of `P` and `Q` and `u` all differentiable
at `x`, then

`∇^C_v ρ = [f(s, t), du(v) + (dμ (ξ, 0))_F₃ u + (dμ (0, η))_F₃ u]`

at `x`, where `ξ = (s^* A)(v)` and `η = (t^* A')(v)` are the local potentials of `A` and `A'`. -/
theorem covariantDerivative_apply_of_eventuallyEq_mk_fiberProd (hC : IsConnectionForm C)
    (hfC : SmoothForm.mpullback _ hf C =
      SmoothForm.mapCoeff (F := EG × EH) (G := EK) (μ.groupLieAlgebraMap (IG.prod IH) IK)
        (FiberProd.prodForm A A'))
    {s : ∀ y, P y} {t : ∀ y, Q y} {u : B → F₃} {ρ : ∀ y, AssociatedBundle K R F₃ y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (ht : MDifferentiableAt IB (IB.prod IH) (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, t y⟩) x)
    (hu : MDifferentiableAt IB 𝓘(ℝ, F₃) u x)
    (hρ : ∀ᶠ y in 𝓝 x, ρ y = mk K (f y (FiberProd.mk (s y) (t y))) (u y))
    (v : TangentSpace IB x) :
    covariantDerivative C ρ x v = mk K (f x (FiberProd.mk (s x) (t x)))
      (mvfderiv IB u x v +
        (fundamentalLinearMap IK K F₃
            ((μ.comp (MonoidHom.inl G H)).groupLieAlgebraMap IG IK
              (mpullback (F := EG) IB (IB.prod IG)
                (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v])) (u x) +
          fundamentalLinearMap IK K F₃
            ((μ.comp (MonoidHom.inr G H)).groupLieAlgebraMap IH IK
              (mpullback (F := EH) IB (IB.prod IH)
                (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, t y⟩) A'.val x ![v])) (u x))) := by
  -- The pair `z = (s, t)` is a section of the fibre product, differentiable at `x`.
  have hz : MDifferentiableAt IB (IB.prod (IG.prod IH)) (fun y ↦
      ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q) ⟨y, FiberProd.mk (s y) (t y)⟩) x :=
    hs.totalSpaceMk_fiberProdMk ht
  -- The section `r = f(s, t)` of `R` is the image under `f` of `z`.
  have hrz : (fun y ↦ ManifoldTotalSpace.homeomorph K R ⟨y, f y (FiberProd.mk (s y) (t y))⟩) =
      fiberwiseMap f ∘ (fun y ↦ ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)
        ⟨y, FiberProd.mk (s y) (t y)⟩) :=
    funext fun y ↦ (fiberwiseMap_homeomorph f ⟨y, FiberProd.mk (s y) (t y)⟩).symm
  have hr : MDifferentiableAt IB (IB.prod IK)
      (fun y ↦ ManifoldTotalSpace.homeomorph K R ⟨y, f y (FiberProd.mk (s y) (t y))⟩) x := by
    rw [hrz]
    exact ((hf _).mdifferentiableAt (by simp)).comp x hz
  -- The local potential of `C` along `r` is `dμ` of the potential `ζ` of `(A, A')` along `z`,
  -- and the components of `ζ` are the potentials of `A` along `s` and of `A'` along `t`.
  have h₁ := SmoothForm.mpullback_comp_apply_of_mpullback_eq_mapCoeff
    (hf := FiberProd.contMDiff_fiberwiseMap_fst) (FiberProd.mapCoeff_fst_prodForm A A').symm hz ![v]
  have h₂ := SmoothForm.mpullback_comp_apply_of_mpullback_eq_mapCoeff
    (hf := FiberProd.contMDiff_fiberwiseMap_snd) (FiberProd.mapCoeff_snd_prodForm A A').symm hz ![v]
  simp only [Function.comp_def, fiberwiseMap_homeomorph, FiberProd.fst_mk, FiberProd.snd_mk]
    at h₁ h₂
  -- The potential `ζ` lives in `EG × EH`, which is the Lie algebra of `G × H` only by definition.
  set ζ : GroupLieAlgebra (IG.prod IH) (G × H) := mpullback (F := EG × EH) IB
    (IB.prod (IG.prod IH)) (fun y ↦ ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q)
      ⟨y, FiberProd.mk (s y) (t y)⟩) (FiberProd.prodForm A A').val x ![v]
  have hpot : mpullback (F := EK) IB (IB.prod IK)
      (fun y ↦ ManifoldTotalSpace.homeomorph K R ⟨y, f y (FiberProd.mk (s y) (t y))⟩) C.val x ![v] =
      μ.groupLieAlgebraMap (IG.prod IH) IK ζ := by
    rw [hrz]
    exact SmoothForm.mpullback_comp_apply_of_mpullback_eq_mapCoeff hfC hz ![v]
  rw [covariantDerivative_apply_of_eventuallyEq_mk hC hr hu hρ, hpot,
    μ.groupLieAlgebraMap_apply_eq_add_of_prod hμ, map_add, MonoidHom.groupLieAlgebraMap_fst,
    MonoidHom.groupLieAlgebraMap_snd, h₁, h₂, LinearMap.add_apply]
  -- Both sides now apply the linear projections to `ζ`: on the left as maps on
  -- `GroupLieAlgebra IG G × GroupLieAlgebra IH H`, on the right as maps on `EG × EH`, which is the
  -- same space by definition of `GroupLieAlgebra`.
  rfl

variable {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [DistribMulAction G F₁] [SMulCommClass G ℝ F₁] [ContinuousSMul G F₁]
  [ContMDiffSMul IG 𝓘(ℝ, F₁) 1 G F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [DistribMulAction H F₂] [SMulCommClass H ℝ F₂] [ContinuousSMul H F₂]
  [ContMDiffSMul IH 𝓘(ℝ, F₂) 1 H F₂]

include hμ in
/-- **The Leibniz rule for products induced from a fibre product.** Let `f : P ×_B Q → R` be a
smooth fibrewise map, let `C` be a connection form on `R`, and let `A`, `A'` be Lie algebra valued
one-forms on `P`, `Q`, such as connection forms, with `f^* C = dμ ∘ (A, A')`. Let `β : F₁ × F₂ → F₃`
be a continuous real-bilinear map with `β (g v) (h w) = μ (g, h) β(v, w)`, and `Ψ_b` fibrewise
products given in frames by `Ψ([p, v], [q, w]) = [f(p, q), β(v, w)]`. For sections `σ` of `P ×_G F₁`
and `τ` of `Q ×_H F₂` differentiable at `x`,

`∇^C_v (Ψ(σ, τ)) = Ψ(∇^A_v σ, τ) + Ψ(σ, ∇^{A'}_v τ)`. -/
theorem covariantDerivative_apply_of_apply_mk_mk_eq_mk (β : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hβ : ∀ (g : G) (h : H) (v : F₁) (w : F₂), β (g • v) (h • w) = μ (g, h) • β v w)
    (Ψ : ∀ b, AssociatedBundle G P F₁ b → AssociatedBundle H Q F₂ b → AssociatedBundle K R F₃ b)
    (hΨ : ∀ b (p : P b) (q : Q b) (v : F₁) (w : F₂),
      Ψ b (mk G p v) (mk H q w) = mk K (f b (FiberProd.mk p q)) (β v w))
    (hC : IsConnectionForm C)
    (hfC : SmoothForm.mpullback _ hf C =
      SmoothForm.mapCoeff (F := EG × EH) (G := EK) (μ.groupLieAlgebraMap (IG.prod IH) IK)
        (FiberProd.prodForm A A'))
    {σ : ∀ y, AssociatedBundle G P F₁ y} {τ : ∀ y, AssociatedBundle H Q F₂ y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₁)) (fun y ↦ TotalSpace.mk' F₁ y (σ y)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₂)) (fun y ↦ TotalSpace.mk' F₂ y (τ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative C (fun y ↦ Ψ y (σ y) (τ y)) x v =
      Ψ x (covariantDerivative A σ x v) (τ x) + Ψ x (σ x) (covariantDerivative A' τ x v) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have := fun b ↦ nonempty_fiber_of_nonempty H Q b
  -- Near `x`, `σ = [s, a]` and `τ = [t, c]` with `s` and `t` the preferred sections at `x`.
  have hs := mdifferentiableAt_preferredSection (IB := IB) (IG := IG) (G := G) (P := P) x
  rw [preferredSection_def] at hs
  have ht := mdifferentiableAt_preferredSection (IB := IB) (IG := IH) (G := H) (P := Q) x
  rw [preferredSection_def] at ht
  obtain ⟨a, ha, hσs, hσd⟩ := exists_eventually_eq_mk_symm_one_covariantDerivative_eq A hσ
  obtain ⟨c, hc, hτt, hτd⟩ := exists_eventually_eq_mk_symm_one_covariantDerivative_eq A' hτ
  set s : ∀ y, P y := fun y ↦ (trivializationAt G P x).symm y 1
  set t : ∀ y, Q y := fun y ↦ (trivializationAt H Q x).symm y 1
  have hβa : MDifferentiableAt IB 𝓘(ℝ, F₂ →L[ℝ] F₃) (fun y ↦ β (a y)) x :=
    β.mdifferentiableAt.comp x ha
  have hΨs : ∀ᶠ y in 𝓝 x, Ψ y (σ y) (τ y) =
      mk K (f y (FiberProd.mk (s y) (t y))) (β (a y) (c y)) := by
    filter_upwards [hσs, hτt] with y h₁ h₂
    rw [h₁, h₂, hΨ]
  -- Each factor of `G × H` acts on the values of `β` through one argument.
  have hl (ξ : GroupLieAlgebra IG G) (a₀ : F₁) (c₀ : F₂) :=
    (μ.comp (MonoidHom.inl G H)).map_fundamentalLinearMap_groupLieAlgebraMap
      (hμ.comp (f := MonoidHom.inl G H) (1 : G) MonoidHom.mdifferentiableAt_inl) (β.flip c₀)
      (fun g w ↦ by simpa using hβ g 1 w c₀) ξ a₀
  have hr (η : GroupLieAlgebra IH H) (a₀ : F₁) (c₀ : F₂) :=
    (μ.comp (MonoidHom.inr G H)).map_fundamentalLinearMap_groupLieAlgebraMap
      (hμ.comp (f := MonoidHom.inr G H) (1 : H) MonoidHom.mdifferentiableAt_inr) (β a₀)
      (fun h w ↦ by simpa using hβ 1 h a₀ w) η c₀
  simp only [ContinuousLinearMap.flip_apply] at hl
  -- The local potentials live in `EG` and `EH`, which are the Lie algebras only by definition.
  set ξ : GroupLieAlgebra IG G := mpullback (F := EG) IB (IB.prod IG)
    (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v]
  set η : GroupLieAlgebra IH H := mpullback (F := EH) IB (IB.prod IH)
    (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, t y⟩) A'.val x ![v]
  -- Both sides are read in the frame `f(s, t)`; the derivative of `β(a, c)` is the product rule.
  rw [covariantDerivative_apply_of_eventuallyEq_mk_fiberProd hμ hf hC hfC hs ht
      (hβa.clm_apply hc) hΨs, hσd, hτd, hσs.self_of_nhds, hτt.self_of_nhds, hΨ, hΨ, ← mk_add,
    ← hl ξ, ← hr η, mvfderiv_clm_apply hβa hc, ← Function.comp_def β, β.mvfderiv_comp_apply ha]
  congr 1
  simp only [map_add, add_apply]
  abel

variable {F₂' : Type*} [NormedAddCommGroup F₂'] [NormedSpace ℝ F₂'] [FiniteDimensional ℝ F₂']
  [DistribMulAction H F₂'] [SMulCommClass H ℝ F₂'] [ContinuousSMul H F₂']
  [ContMDiffSMul IH 𝓘(ℝ, F₂') 1 H F₂']

include hμ in
/-- **The Leibniz rule for trilinear products induced from a fibre product**, with two factors
associated with `Q`. Let `f : P ×_B Q → R` and the one-forms `A`, `A'`, `C` be as in
`TauCeti.AssociatedBundle.covariantDerivative_apply_of_apply_mk_mk_eq_mk`, let `T` be a continuous
real-trilinear map with `T (g v) (h w) (h w') = μ (g, h) T(v, w, w')`, and `Ψ_b` fibrewise products
given in frames by `Ψ([p, v], [q, w], [q, w']) = [f(p, q), T(v, w, w')]`. Then

`∇^C_v (Ψ(σ, τ, τ')) = Ψ(∇^A_v σ, τ, τ') + Ψ(σ, ∇^{A'}_v τ, τ') + Ψ(σ, τ, ∇^{A'}_v τ')`.

For `T` the product of `v` with two complex numbers this is the rule for `V ⊗ E²`, with `E` a
line. -/
theorem covariantDerivative_apply_of_apply_mk_mk_mk_eq_mk (T : F₁ →L[ℝ] F₂ →L[ℝ] F₂' →L[ℝ] F₃)
    (hT : ∀ (g : G) (h : H) (v : F₁) (w : F₂) (w' : F₂'),
      T (g • v) (h • w) (h • w') = μ (g, h) • T v w w')
    (Ψ : ∀ b, AssociatedBundle G P F₁ b → AssociatedBundle H Q F₂ b →
      AssociatedBundle H Q F₂' b → AssociatedBundle K R F₃ b)
    (hΨ : ∀ b (p : P b) (q : Q b) (v : F₁) (w : F₂) (w' : F₂'),
      Ψ b (mk G p v) (mk H q w) (mk H q w') = mk K (f b (FiberProd.mk p q)) (T v w w'))
    (hC : IsConnectionForm C)
    (hfC : SmoothForm.mpullback _ hf C =
      SmoothForm.mapCoeff (F := EG × EH) (G := EK) (μ.groupLieAlgebraMap (IG.prod IH) IK)
        (FiberProd.prodForm A A'))
    {σ : ∀ y, AssociatedBundle G P F₁ y} {τ : ∀ y, AssociatedBundle H Q F₂ y}
    {τ' : ∀ y, AssociatedBundle H Q F₂' y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₁)) (fun y ↦ TotalSpace.mk' F₁ y (σ y)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₂)) (fun y ↦ TotalSpace.mk' F₂ y (τ y)) x)
    (hτ' : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₂')) (fun y ↦ TotalSpace.mk' F₂' y (τ' y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative C (fun y ↦ Ψ y (σ y) (τ y) (τ' y)) x v =
      Ψ x (covariantDerivative A σ x v) (τ x) (τ' x) +
        Ψ x (σ x) (covariantDerivative A' τ x v) (τ' x) +
          Ψ x (σ x) (τ x) (covariantDerivative A' τ' x v) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have := fun b ↦ nonempty_fiber_of_nonempty H Q b
  -- Near `x`, `σ = [s, a]`, `τ = [t, c]` and `τ' = [t, c']` in the preferred sections at `x`.
  have hs := mdifferentiableAt_preferredSection (IB := IB) (IG := IG) (G := G) (P := P) x
  rw [preferredSection_def] at hs
  have ht := mdifferentiableAt_preferredSection (IB := IB) (IG := IH) (G := H) (P := Q) x
  rw [preferredSection_def] at ht
  obtain ⟨a, ha, hσs, hσd⟩ := exists_eventually_eq_mk_symm_one_covariantDerivative_eq A hσ
  obtain ⟨c, hc, hτt, hτd⟩ := exists_eventually_eq_mk_symm_one_covariantDerivative_eq A' hτ
  obtain ⟨c', hc', hτt', hτd'⟩ := exists_eventually_eq_mk_symm_one_covariantDerivative_eq A' hτ'
  set s : ∀ y, P y := fun y ↦ (trivializationAt G P x).symm y 1
  set t : ∀ y, Q y := fun y ↦ (trivializationAt H Q x).symm y 1
  -- Without these, instance search for the normed structure of the iterated spaces of continuous
  -- linear maps in `hTa` exceeds its default heartbeat budget.
  let _ : NormedAddCommGroup (F₂' →L[ℝ] F₃) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (F₂' →L[ℝ] F₃) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (F₂ →L[ℝ] F₂' →L[ℝ] F₃) := ContinuousLinearMap.toNormedAddCommGroup
  have hTa : MDifferentiableAt IB 𝓘(ℝ, F₂ →L[ℝ] F₂' →L[ℝ] F₃) (fun y ↦ T (a y)) x :=
    T.mdifferentiableAt.comp x ha
  have hTac := hTa.clm_apply hc
  have hΨs : ∀ᶠ y in 𝓝 x, Ψ y (σ y) (τ y) (τ' y) =
      mk K (f y (FiberProd.mk (s y) (t y))) (T (a y) (c y) (c' y)) := by
    filter_upwards [hσs, hτt, hτt'] with y h₁ h₂ h₃
    rw [h₁, h₂, h₃, hΨ]
  -- `G` acts on the values of `T` through the first argument, `H` through the other two.
  have hl (ξ : GroupLieAlgebra IG G) (a₀ : F₁) (c₀ : F₂) (c₁ : F₂') :=
    (μ.comp (MonoidHom.inl G H)).map_fundamentalLinearMap_groupLieAlgebraMap
      (hμ.comp (f := MonoidHom.inl G H) (1 : G) MonoidHom.mdifferentiableAt_inl)
      ((ContinuousLinearMap.apply ℝ F₃ c₁).comp (T.flip c₀))
      (fun g w ↦ by simpa using hT g 1 w c₀ c₁) ξ a₀
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.apply_apply] at hl
  have hr (η : GroupLieAlgebra IH H) (a₀ : F₁) (c₀ : F₂) (c₁ : F₂') :=
    (μ.comp (MonoidHom.inr G H)).fundamentalLinearMap_groupLieAlgebraMap_apply_apply_eq_add
      (hμ.comp (f := MonoidHom.inr G H) (1 : H) MonoidHom.mdifferentiableAt_inr) (T a₀)
      (fun h w w' ↦ by simpa using hT 1 h a₀ w w') η c₀ c₁
  -- The local potentials live in `EG` and `EH`, which are the Lie algebras only by definition.
  set ξ : GroupLieAlgebra IG G := mpullback (F := EG) IB (IB.prod IG)
    (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v]
  set η : GroupLieAlgebra IH H := mpullback (F := EH) IB (IB.prod IH)
    (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, t y⟩) A'.val x ![v]
  rw [covariantDerivative_apply_of_eventuallyEq_mk_fiberProd hμ hf hC hfC hs ht
      (hTac.clm_apply hc') hΨs, hσd, hτd, hτd', hσs.self_of_nhds, hτt.self_of_nhds,
    hτt'.self_of_nhds, hΨ, hΨ, hΨ, ← mk_add, ← mk_add, ← hl ξ, hr η,
    mvfderiv_clm_apply hTac hc', mvfderiv_clm_apply hTa hc, ← Function.comp_def T,
    T.mvfderiv_comp_apply ha]
  congr 1
  simp only [map_add, add_apply]
  abel

end TauCeti.AssociatedBundle
