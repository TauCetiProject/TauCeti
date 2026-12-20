/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Invariant
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.IsometricAction
public import TauCeti.Topology.VectorBundle.IsometricAction.Prod
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.ProductAction
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Logic.Function.Update

/-!
# Equivariant quantization of the cut-off external product

Let compact groups `G₁` and `G₂`, which are boundaryless manifolds (for instance compact Lie
groups), act on compact manifolds `M₁` and `M₂` by diffeomorphisms `ρ₁ g`, `ρ₂ h`, and on Hermitian
bundles `E₀`, `E₁` over `M₁` and `F₀`, `F₁` over `M₂` by fibrewise linear isometries
(`TauCeti.IsometricBundleAction`). Then `G₁ × G₂` acts on `M₁ × M₂` coordinatewise, and on the
direct sums `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` and `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` of external tensor products by the tensor
products of the factor actions on each summand
(`TauCeti.IsometricBundleAction.externalTensor`, `TauCeti.IsometricBundleAction.prod`).

For invariant elliptic symbols `a : E₀ → E₁` on `M₁` and `b : F₀ → F₁` on `M₂`, this file shows that
the cut-off external product `A_χ(a, a†, b, b†)` (`TauCeti.sectionExternalProductCotangentSymbol`)
is the principal symbol of an elliptic classical pseudodifferential operator between the two direct
sums that commutes with the action of `G₁ × G₂`
(`exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_and_apply_eq`
in the namespace `TauCeti`).
Such an operator has an equivariant index in the representation ring of `G₁ × G₂`
(`TauCeti.sectionChartSobolevEquivariantIndex`). This is the equivariant quantization of the
product symbol of Atiyah and Singer.

The operator is the Haar average of any quantization of `A_χ`
(`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq`). The averaging needs three
facts about the product action, which this file derives from the corresponding facts about the
factors:

* `A_χ` is invariant under the product action, since `a`, `b` and the weights `q₁`, `q₂` of the
  cutoff are invariant
  (`TauCeti.prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`);
* the fibre maps of the product action are smooth in trivializations, jointly in the group element
  and the point, since those of the factors are
  (`TauCeti.ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod`,
  `Bundle.Prod.contMDiffOn_continuousLinearMapAt_prodMap_symmL`);
* the fibre maps read from the moved points `(ρ g)⁻¹ p` agree with the isometric action, which
  reads them from the points `g⁻¹ • p`, because `(ρ g)⁻¹ p = g⁻¹ • p`.

The action of a factor enters through fibre maps `A g x : E((ρ g)⁻¹ x) → E x` and
`B g x : E x → E((ρ g)⁻¹ x)`, read from the moved point `(ρ g)⁻¹ x` rather than from `g⁻¹ • x`,
which is only propositionally equal to it. This is the form in which the Haar averaging theorems
state an action.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §5,
  (5.5)–(5.6), pp. 516–517 (averaging over a compact group) and §9, pp. 526–530 (the external
  product of equivariant elliptic operators).
-/

public section

noncomputable section

open Bundle Function Set
open scoped ContDiff Manifold TensorProduct TauCeti.IndependentProd

namespace TauCeti

/-! ### Fibre maps that move sections as an isometric action does -/

section FibreMap

variable {B : Type*} {E : B → Type*} [∀ x, Zero (E x)] {G : Type*} [Group G] [MulAction G B]
  {E' : B → Type*} {u : G → B → B}

/-- Fibre maps `A g x : E(u g x) → E' x` that agree with `Φ g x : E(g⁻¹ • x) → E' x` on the values
of every section agree with it on vectors that are equal up to `u g x = g⁻¹ • x`. -/
private theorem apply_eq_of_heq_of_forall_section {A : ∀ g x, E (u g x) → E' x}
    {Φ : ∀ (g : G) x, E (g⁻¹ • x) → E' x} (hu : ∀ g x, u g x = g⁻¹ • x)
    (hA : ∀ g (s : ∀ x, E x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x))) (g : G) (x : B)
    {v : E (u g x)} {v' : E (g⁻¹ • x)} (hv : v ≍ v') : A g x v = Φ g x v' := by
  classical
  have h := hA g (update 0 (u g x) v) x
  rwa [update_self, update_apply_of_heq (0 : ∀ z, E z) (hu g x) hv] at h

/-- Fibre maps `B g x : E x → E'(u g x)` that agree with `Φ g⁻¹ (u g x) : E(g⁻¹⁻¹ • u g x) →
E'(u g x)` on the values of every section agree with it on vectors that are equal up to
`x = g⁻¹⁻¹ • u g x`. -/
private theorem apply_eq_of_heq_of_forall_section' {B' : ∀ g x, E x → E' (u g x)}
    {Φ : ∀ (g : G) x, E (g⁻¹ • x) → E' x} (hu : ∀ g x, u g x = g⁻¹ • x)
    (hB : ∀ g (s : ∀ x, E x) x, B' g x (s x) = Φ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x))) (g : G) (x : B)
    {v : E x} {v' : E (g⁻¹⁻¹ • u g x)} (hv : v ≍ v') : B' g x v = Φ g⁻¹ (u g x) v' := by
  classical
  have h := hB g (update 0 x v) x
  rwa [update_self, update_apply_of_heq (0 : ∀ z, E z)
    (by rw [hu, inv_inv, smul_inv_smul] : x = g⁻¹⁻¹ • u g x) hv] at h

end FibreMap

section Isometric

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℂ F E]
  {G : Type*} [Group G] [MulAction G B] (Φ : IsometricBundleAction ℂ F E G) {u : G → B → B}
  {A : ∀ g x, E (u g x) →L[ℂ] E x} {B' : ∀ g x, E x →L[ℂ] E (u g x)}

/-- Fibre maps `A g x : E(u g x) → E x` and `B g x : E x → E(u g x)` that move sections as the
isometric action of `g` and of `g⁻¹` does are inverse to each other: `A g x ∘ B g x = 1`. -/
private theorem apply_apply_eq_of_forall_section
    (hA : ∀ g (s : ∀ x, E x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x)))
    (hB : ∀ g (s : ∀ x, E x) x, B' g x (s x) = Φ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (g : G) (x : B) (v : E x) : A g x (B' g x v) = v := by
  classical
  have h₁ := hB g (update 0 x v) x
  have h₂ := hA g (fun z ↦ Φ g⁻¹ z (update (0 : ∀ z, E z) x v (g⁻¹⁻¹ • z))) x
  rw [update_self] at h₁
  rw [h₁, h₂, Φ.apply_inv_apply, update_self]

/-- Fibre maps `A g x : E(u g x) → E x` that move sections as the isometric action does preserve
the inner products of the fibres, when `u g x = g⁻¹ • x`. -/
private theorem inner_apply_apply_of_forall_section (hu : ∀ g x, u g x = g⁻¹ • x)
    (hA : ∀ g (s : ∀ x, E x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x))) (g : G) (x : B)
    (v w : E (u g x)) : inner ℂ (A g x v) (A g x w) = inner ℂ v w := by
  classical
  have key (s s' : ∀ z, E z) :
      inner ℂ (A g x (s (u g x))) (A g x (s' (u g x))) = inner ℂ (s (u g x)) (s' (u g x)) := by
    rw [hA, hA, LinearIsometry.inner_map_map, hu]
  simpa using key (update 0 (u g x) v) (update 0 (u g x) w)

/-- Fibre maps `A g x : E(u g x) → E x` and `B g x : E x → E(u g x)` that move sections as the
isometric action of `g` and of `g⁻¹` does are adjoint to each other, when `u g x = g⁻¹ • x`. -/
private theorem inner_apply_eq_inner_apply_of_forall_section (hu : ∀ g x, u g x = g⁻¹ • x)
    (hA : ∀ g (s : ∀ x, E x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x)))
    (hB : ∀ g (s : ∀ x, E x) x, B' g x (s x) = Φ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (g : G) (x : B) (v : E (u g x)) (w : E x) :
    inner ℂ (A g x v) w = inner ℂ v (B' g x w) := by
  rw [← inner_apply_apply_of_forall_section Φ hu hA g x v (B' g x w),
    apply_apply_eq_of_forall_section Φ hA hB]

end Isometric

section ExternalTensor

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, FiniteDimensional ℂ (V x)] [FiberBundle F V]
  [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : N → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ y, NormedAddCommGroup (W y)]
  [∀ y, InnerProductSpace ℂ (W y)] [∀ y, FiniteDimensional ℂ (W y)] [FiberBundle F' W]
  [VectorBundle ℂ F' W]
  {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]
  (Φ : IsometricBundleAction ℂ F V G) (Ψ : IsometricBundleAction ℂ F' W H)
  {u : G → M → M} {u' : H → N → N}

/-- Tensor products of fibre maps `A g x : V(u g x) → V x` and `C h y : W(u' h y) → W y` that move
sections as `Φ` and `Ψ` do move sections of `V ⊠ W` as the product action of `G × H` does. -/
private theorem mapL_apply_eq_externalTensor_apply {A : ∀ g x, V (u g x) →L[ℂ] V x}
    {C : ∀ h y, W (u' h y) →L[ℂ] W y} (hu : ∀ g x, u g x = g⁻¹ • x)
    (hu' : ∀ h y, u' h y = h⁻¹ • y)
    (hA : ∀ g (s : ∀ x, V x) x, A g x (s (u g x)) = Φ g x (s (g⁻¹ • x)))
    (hC : ∀ h (s : ∀ y, W y) y, C h y (s (u' h y)) = Ψ h y (s (h⁻¹ • y)))
    (g : G × H) (p : M × N) (t : ∀ q, ExternalTensor ℂ V W q) :
    ExternalTensor.mapL (p := (u g.1 p.1, u' g.2 p.2)) (q := p) (A g.1 p.1) (C g.2 p.2)
        (t (u g.1 p.1, u' g.2 p.2)) =
      Φ.externalTensor Ψ g p (t (g⁻¹ • p)) := by
  have hp : ((u g.1 p.1, u' g.2 p.2) : M × N) = g⁻¹ • p := Prod.ext (hu g.1 p.1) (hu' g.2 p.2)
  rw [ExternalTensor.mapL_apply, IsometricBundleAction.externalTensor_apply,
    ExternalTensor.mapIsometry_apply]
  exact ExternalTensor.map_eq_map_of_heq hp
    (fun _ _ h ↦ apply_eq_of_heq_of_forall_section (Φ := fun g x v ↦ Φ g x v) hu hA g.1 p.1 h)
    (fun _ _ h ↦ apply_eq_of_heq_of_forall_section (Φ := fun h y w ↦ Ψ h y w) hu' hC g.2 p.2 h)
    (congr_arg_heq t hp)

/-- Tensor products of fibre maps `B g x : V x → V(u g x)` and `D h y : W y → W(u' h y)` that move
sections as `Φ` and `Ψ` move them by `g⁻¹` and `h⁻¹` move sections of `V ⊠ W` as the product
action of `(g, h)⁻¹` does. -/
private theorem mapL_apply_eq_externalTensor_inv_apply {B : ∀ g x, V x →L[ℂ] V (u g x)}
    {D : ∀ h y, W y →L[ℂ] W (u' h y)} (hu : ∀ g x, u g x = g⁻¹ • x)
    (hu' : ∀ h y, u' h y = h⁻¹ • y)
    (hB : ∀ g (s : ∀ x, V x) x, B g x (s x) = Φ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (hD : ∀ h (s : ∀ y, W y) y, D h y (s y) = Ψ h⁻¹ (u' h y) (s (h⁻¹⁻¹ • u' h y)))
    (g : G × H) (p : M × N) (t : ∀ q, ExternalTensor ℂ V W q) :
    ExternalTensor.mapL (p := p) (q := (u g.1 p.1, u' g.2 p.2)) (B g.1 p.1) (D g.2 p.2) (t p) =
      Φ.externalTensor Ψ g⁻¹ (u g.1 p.1, u' g.2 p.2) (t (g⁻¹⁻¹ • (u g.1 p.1, u' g.2 p.2))) := by
  have hp : p = g⁻¹⁻¹ • ((u g.1 p.1, u' g.2 p.2) : M × N) := by
    rw [show ((u g.1 p.1, u' g.2 p.2) : M × N) = g⁻¹ • p from Prod.ext (hu g.1 p.1) (hu' g.2 p.2),
      inv_inv, smul_inv_smul]
  rw [ExternalTensor.mapL_apply, IsometricBundleAction.externalTensor_apply,
    ExternalTensor.mapIsometry_apply]
  exact ExternalTensor.map_eq_map_of_heq hp
    (fun _ _ h ↦ apply_eq_of_heq_of_forall_section' (Φ := fun g x v ↦ Φ g x v) hu hB g.1 p.1 h)
    (fun _ _ h ↦ apply_eq_of_heq_of_forall_section' (Φ := fun h y w ↦ Ψ h y w) hu' hD g.2 p.2 h)
    (congr_arg_heq t hp)

end ExternalTensor

section Sum

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
  {V₀ : M → Type*} [TopologicalSpace (TotalSpace F₀ V₀)] [∀ x, NormedAddCommGroup (V₀ x)]
  [∀ x, InnerProductSpace ℂ (V₀ x)] [∀ x, FiniteDimensional ℂ (V₀ x)] [FiberBundle F₀ V₀]
  [VectorBundle ℂ F₀ V₀]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, NormedAddCommGroup (V₁ x)]
  [∀ x, InnerProductSpace ℂ (V₁ x)] [∀ x, FiniteDimensional ℂ (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℂ F₁ V₁]
  {F₀' : Type*} [NormedAddCommGroup F₀'] [NormedSpace ℂ F₀'] [FiniteDimensional ℂ F₀']
  {W₀ : N → Type*} [TopologicalSpace (TotalSpace F₀' W₀)] [∀ y, NormedAddCommGroup (W₀ y)]
  [∀ y, InnerProductSpace ℂ (W₀ y)] [∀ y, FiniteDimensional ℂ (W₀ y)] [FiberBundle F₀' W₀]
  [VectorBundle ℂ F₀' W₀]
  {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace ℂ F₁'] [FiniteDimensional ℂ F₁']
  {W₁ : N → Type*} [TopologicalSpace (TotalSpace F₁' W₁)] [∀ y, NormedAddCommGroup (W₁ y)]
  [∀ y, InnerProductSpace ℂ (W₁ y)] [∀ y, FiniteDimensional ℂ (W₁ y)] [FiberBundle F₁' W₁]
  [VectorBundle ℂ F₁' W₁]
  {G H : Type*} [Group G] [Group H] [MulAction G M] [MulAction H N]
  (Φ₀ : IsometricBundleAction ℂ F₀ V₀ G) (Φ₁ : IsometricBundleAction ℂ F₁ V₁ G)
  (Ψ₀ : IsometricBundleAction ℂ F₀' W₀ H) (Ψ₁ : IsometricBundleAction ℂ F₁' W₁ H)
  {u : G → M → M} {u' : H → N → N} (hu : ∀ g x, u g x = g⁻¹ • x) (hu' : ∀ h y, u' h y = h⁻¹ • y)

omit [FiniteDimensional ℂ F₀] [FiniteDimensional ℂ F₁] [FiniteDimensional ℂ F₀']
  [FiniteDimensional ℂ F₁'] [∀ x, FiniteDimensional ℂ (V₀ x)] [∀ x, FiniteDimensional ℂ (V₁ x)]
  [∀ y, FiniteDimensional ℂ (W₀ y)] [∀ y, FiniteDimensional ℂ (W₁ y)] in
/-- On a fibre of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁`, the componentwise maps `(f₀ ⊗ g₀) ⊕ (f₁ ⊗ g₁)` act through
the tensor products of the underlying linear maps. -/
private theorem prodMap_mapL_apply {p q : M × N} (f₀ : V₀ p.1 →L[ℂ] V₀ q.1)
    (g₀ : W₀ p.2 →L[ℂ] W₀ q.2) (f₁ : V₁ p.1 →L[ℂ] V₁ q.1) (g₁ : W₁ p.2 →L[ℂ] W₁ q.2)
    (y : (ExternalTensor ℂ V₀ W₀ ×ᵇ ExternalTensor ℂ V₁ W₁) p) :
    (ExternalTensor.mapL f₀ g₀).prodMap (ExternalTensor.mapL f₁ g₁) y =
      LinearMap.prodMap
        (TensorProduct.map (f₀ : V₀ p.1 →ₗ[ℂ] V₀ q.1) (g₀ : W₀ p.2 →ₗ[ℂ] W₀ q.2) :
          ExternalTensor ℂ V₀ W₀ p →ₗ[ℂ] ExternalTensor ℂ V₀ W₀ q)
        (TensorProduct.map (f₁ : V₁ p.1 →ₗ[ℂ] V₁ q.1) (g₁ : W₁ p.2 →ₗ[ℂ] W₁ q.2) :
          ExternalTensor ℂ V₁ W₁ p →ₗ[ℂ] ExternalTensor ℂ V₁ W₁ q) y :=
  Prod.ext (ExternalTensor.mapL_apply _ _ _) (ExternalTensor.mapL_apply _ _ _)

include hu hu' in
/-- Componentwise tensor products `(A₀ ⊗ C₀) ⊕ (A₁ ⊗ C₁)` of fibre maps that move sections as the
factor actions do move sections of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁` as the product action of `G × H` does. -/
private theorem prodMap_mapL_apply_eq_prod_externalTensor_apply
    {A₀ : ∀ g x, V₀ (u g x) →L[ℂ] V₀ x} {A₁ : ∀ g x, V₁ (u g x) →L[ℂ] V₁ x}
    {C₀ : ∀ h y, W₀ (u' h y) →L[ℂ] W₀ y} {C₁ : ∀ h y, W₁ (u' h y) →L[ℂ] W₁ y}
    (hA₀ : ∀ g (s : ∀ x, V₀ x) x, A₀ g x (s (u g x)) = Φ₀ g x (s (g⁻¹ • x)))
    (hA₁ : ∀ g (s : ∀ x, V₁ x) x, A₁ g x (s (u g x)) = Φ₁ g x (s (g⁻¹ • x)))
    (hC₀ : ∀ h (s : ∀ y, W₀ y) y, C₀ h y (s (u' h y)) = Ψ₀ h y (s (h⁻¹ • y)))
    (hC₁ : ∀ h (s : ∀ y, W₁ y) y, C₁ h y (s (u' h y)) = Ψ₁ h y (s (h⁻¹ • y)))
    (g : G × H) (p : M × N) (t : ∀ q, (ExternalTensor ℂ V₀ W₀ ×ᵇ ExternalTensor ℂ V₁ W₁) q) :
    (ExternalTensor.mapL (p := (u g.1 p.1, u' g.2 p.2)) (q := p) (A₀ g.1 p.1)
        (C₀ g.2 p.2)).prodMap
      (ExternalTensor.mapL (p := (u g.1 p.1, u' g.2 p.2)) (q := p) (A₁ g.1 p.1) (C₁ g.2 p.2))
        (t (u g.1 p.1, u' g.2 p.2)) =
      (Φ₀.externalTensor Ψ₀).prod (Φ₁.externalTensor Ψ₁) g p (t (g⁻¹ • p)) := by
  rw [IsometricBundleAction.prod_apply]
  exact Prod.ext
    (mapL_apply_eq_externalTensor_apply Φ₀ Ψ₀ hu hu' hA₀ hC₀ g p fun q ↦ (t q).1)
    (mapL_apply_eq_externalTensor_apply Φ₁ Ψ₁ hu hu' hA₁ hC₁ g p fun q ↦ (t q).2)

include hu hu' in
/-- Componentwise tensor products `(B₀ ⊗ D₀) ⊕ (B₁ ⊗ D₁)` of fibre maps that move sections as the
factor actions of `g⁻¹` and `h⁻¹` do move sections of `V₀ ⊠ W₀ ⊕ V₁ ⊠ W₁` as the product action of
`(g, h)⁻¹` does. -/
private theorem prodMap_mapL_apply_eq_prod_externalTensor_inv_apply
    {B₀ : ∀ g x, V₀ x →L[ℂ] V₀ (u g x)} {B₁ : ∀ g x, V₁ x →L[ℂ] V₁ (u g x)}
    {D₀ : ∀ h y, W₀ y →L[ℂ] W₀ (u' h y)} {D₁ : ∀ h y, W₁ y →L[ℂ] W₁ (u' h y)}
    (hB₀ : ∀ g (s : ∀ x, V₀ x) x, B₀ g x (s x) = Φ₀ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (hB₁ : ∀ g (s : ∀ x, V₁ x) x, B₁ g x (s x) = Φ₁ g⁻¹ (u g x) (s (g⁻¹⁻¹ • u g x)))
    (hD₀ : ∀ h (s : ∀ y, W₀ y) y, D₀ h y (s y) = Ψ₀ h⁻¹ (u' h y) (s (h⁻¹⁻¹ • u' h y)))
    (hD₁ : ∀ h (s : ∀ y, W₁ y) y, D₁ h y (s y) = Ψ₁ h⁻¹ (u' h y) (s (h⁻¹⁻¹ • u' h y)))
    (g : G × H) (p : M × N) (t : ∀ q, (ExternalTensor ℂ V₀ W₀ ×ᵇ ExternalTensor ℂ V₁ W₁) q) :
    (ExternalTensor.mapL (p := p) (q := (u g.1 p.1, u' g.2 p.2)) (B₀ g.1 p.1)
        (D₀ g.2 p.2)).prodMap
      (ExternalTensor.mapL (p := p) (q := (u g.1 p.1, u' g.2 p.2)) (B₁ g.1 p.1) (D₁ g.2 p.2))
        (t p) =
      (Φ₀.externalTensor Ψ₀).prod (Φ₁.externalTensor Ψ₁) g⁻¹ (u g.1 p.1, u' g.2 p.2)
        (t (g⁻¹⁻¹ • (u g.1 p.1, u' g.2 p.2))) := by
  rw [IsometricBundleAction.prod_apply]
  exact Prod.ext
    (mapL_apply_eq_externalTensor_inv_apply Φ₀ Ψ₀ hu hu' hB₀ hD₀ g p fun q ↦ (t q).1)
    (mapL_apply_eq_externalTensor_inv_apply Φ₁ Ψ₁ hu hu' hB₁ hD₁ g p fun q ↦ (t q).2)

end Sum

attribute [local instance] prodEuclideanChartedSpace

section Smooth

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {X₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ X₀)] [∀ x, NormedAddCommGroup (X₀ x)]
  [∀ x, InnerProductSpace ℂ (X₀ x)] [FiberBundle V₀ X₀] [VectorBundle ℂ V₀ X₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {X₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ X₁)] [∀ x, NormedAddCommGroup (X₁ x)]
  [∀ x, InnerProductSpace ℂ (X₁ x)] [FiberBundle V₁ X₁] [VectorBundle ℂ V₁ X₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {Y₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ Y₀)] [∀ y, NormedAddCommGroup (Y₀ y)]
  [∀ y, InnerProductSpace ℂ (Y₀ y)] [FiberBundle W₀ Y₀] [VectorBundle ℂ W₀ Y₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {Y₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ Y₁)] [∀ y, NormedAddCommGroup (Y₁ y)]
  [∀ y, InnerProductSpace ℂ (Y₁ y)] [FiberBundle W₁ Y₁] [VectorBundle ℂ W₁ Y₁]
  {EG₁ : Type*} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] {HG₁ : Type*} [TopologicalSpace HG₁]
  {IG₁ : ModelWithCorners ℝ EG₁ HG₁} {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁]
  {EG₂ : Type*} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] {HG₂ : Type*} [TopologicalSpace HG₂]
  {IG₂ : ModelWithCorners ℝ EG₂ HG₂} {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂]
  {u₁ : G₁ → M₁ → M₁} {u₂ : G₂ → M₂ → M₂}

/-- Componentwise tensor products `(A₀ ⊗ C₀) ⊕ (A₁ ⊗ C₁)` of families of fibre maps ending at the
given points, smooth in trivializations jointly in the group element and the point, are smooth in
the trivializations of `X₀ ⊠ Y₀ ⊕ X₁ ⊠ Y₁`, jointly on `(G₁ × G₂) × (M₁ × M₂)`. -/
private theorem contMDiffOn_continuousLinearMapAt_prodMap_mapL_symmL
    {A₀ : ∀ g x, X₀ (u₁ g x) →L[ℂ] X₀ x} {A₁ : ∀ g x, X₁ (u₁ g x) →L[ℂ] X₁ x}
    {C₀ : ∀ h y, Y₀ (u₂ h y) →L[ℂ] Y₀ y} {C₁ : ∀ h y, Y₁ (u₂ h y) →L[ℂ] Y₁ y}
    (hA₀ : ∀ (t : Trivialization V₀ (π V₀ X₀)) [MemTrivializationAtlas t]
      (t' : Trivialization V₀ (π V₀ X₀)) [MemTrivializationAtlas t'] (v : V₀),
        ContMDiffOn (IG₁.prod 𝓘(ℝ, CoordinateSpace n₁)) 𝓘(ℝ, V₀) ∞
          (fun p : G₁ × M₁ ↦ t'.continuousLinearMapAt ℂ p.2 (A₀ p.1 p.2 (t.symmL ℂ (u₁ p.1 p.2) v)))
          {p | p.2 ∈ t'.baseSet ∧ u₁ p.1 p.2 ∈ t.baseSet})
    (hA₁ : ∀ (t : Trivialization V₁ (π V₁ X₁)) [MemTrivializationAtlas t]
      (t' : Trivialization V₁ (π V₁ X₁)) [MemTrivializationAtlas t'] (v : V₁),
        ContMDiffOn (IG₁.prod 𝓘(ℝ, CoordinateSpace n₁)) 𝓘(ℝ, V₁) ∞
          (fun p : G₁ × M₁ ↦ t'.continuousLinearMapAt ℂ p.2 (A₁ p.1 p.2 (t.symmL ℂ (u₁ p.1 p.2) v)))
          {p | p.2 ∈ t'.baseSet ∧ u₁ p.1 p.2 ∈ t.baseSet})
    (hC₀ : ∀ (t : Trivialization W₀ (π W₀ Y₀)) [MemTrivializationAtlas t]
      (t' : Trivialization W₀ (π W₀ Y₀)) [MemTrivializationAtlas t'] (w : W₀),
        ContMDiffOn (IG₂.prod 𝓘(ℝ, CoordinateSpace n₂)) 𝓘(ℝ, W₀) ∞
          (fun p : G₂ × M₂ ↦ t'.continuousLinearMapAt ℂ p.2 (C₀ p.1 p.2 (t.symmL ℂ (u₂ p.1 p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ u₂ p.1 p.2 ∈ t.baseSet})
    (hC₁ : ∀ (t : Trivialization W₁ (π W₁ Y₁)) [MemTrivializationAtlas t]
      (t' : Trivialization W₁ (π W₁ Y₁)) [MemTrivializationAtlas t'] (w : W₁),
        ContMDiffOn (IG₂.prod 𝓘(ℝ, CoordinateSpace n₂)) 𝓘(ℝ, W₁) ∞
          (fun p : G₂ × M₂ ↦ t'.continuousLinearMapAt ℂ p.2 (C₁ p.1 p.2 (t.symmL ℂ (u₂ p.1 p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ u₂ p.1 p.2 ∈ t.baseSet})
    (t : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (π _ (ExternalTensor ℂ X₀ Y₀ ×ᵇ ExternalTensor ℂ X₁ Y₁))) [MemTrivializationAtlas t]
    (t' : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (π _ (ExternalTensor ℂ X₀ Y₀ ×ᵇ ExternalTensor ℂ X₁ Y₁))) [MemTrivializationAtlas t']
    (w : ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁) :
    ContMDiffOn ((IG₁.prod IG₂).prod 𝓘(ℝ, CoordinateSpace (n₁ + n₂)))
      𝓘(ℝ, ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁) ∞
      (fun p : (G₁ × G₂) × (M₁ × M₂) ↦ t'.continuousLinearMapAt ℂ p.2
        ((ExternalTensor.mapL (p := (u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2)) (q := p.2) (A₀ p.1.1 p.2.1)
            (C₀ p.1.2 p.2.2)).prodMap
          (ExternalTensor.mapL (p := (u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2)) (q := p.2) (A₁ p.1.1 p.2.1)
            (C₁ p.1.2 p.2.2))
          (t.symmL ℂ (u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2) w)))
      {p | p.2 ∈ t'.baseSet ∧ (u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2) ∈ t.baseSet} :=
  (Bundle.Prod.contMDiffOn_continuousLinearMapAt_prodMap_symmL
    (a := fun p : (G₁ × G₂) × (M₁ × M₂) ↦ ((u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2) : M₁ × M₂))
    (c := fun p ↦ p.2)
    (fun e _ e' _ v ↦ (ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod hA₀ hC₀ e e'
      v).mono fun _ hp ↦ ⟨hp.2, hp.1⟩)
    (fun e _ e' _ v ↦ (ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod hA₁ hC₁ e e'
      v).mono fun _ hp ↦ ⟨hp.2, hp.1⟩)
    t t' w).mono fun _ hp ↦ ⟨hp.2, hp.1⟩

/-- Componentwise tensor products `(B₀ ⊗ D₀) ⊕ (B₁ ⊗ D₁)` of families of fibre maps starting at the
given points, smooth in trivializations jointly in the group element and the point, are smooth in
the trivializations of `X₀ ⊠ Y₀ ⊕ X₁ ⊠ Y₁`, jointly on `(G₁ × G₂) × (M₁ × M₂)`. -/
private theorem contMDiffOn_continuousLinearMapAt_prodMap_mapL_symmL'
    {B₀ : ∀ g x, X₀ x →L[ℂ] X₀ (u₁ g x)} {B₁ : ∀ g x, X₁ x →L[ℂ] X₁ (u₁ g x)}
    {D₀ : ∀ h y, Y₀ y →L[ℂ] Y₀ (u₂ h y)} {D₁ : ∀ h y, Y₁ y →L[ℂ] Y₁ (u₂ h y)}
    (hB₀ : ∀ (t : Trivialization V₀ (π V₀ X₀)) [MemTrivializationAtlas t]
      (t' : Trivialization V₀ (π V₀ X₀)) [MemTrivializationAtlas t'] (v : V₀),
        ContMDiffOn (IG₁.prod 𝓘(ℝ, CoordinateSpace n₁)) 𝓘(ℝ, V₀) ∞
          (fun p : G₁ × M₁ ↦ t'.continuousLinearMapAt ℂ (u₁ p.1 p.2) (B₀ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ u₁ p.1 p.2 ∈ t'.baseSet})
    (hB₁ : ∀ (t : Trivialization V₁ (π V₁ X₁)) [MemTrivializationAtlas t]
      (t' : Trivialization V₁ (π V₁ X₁)) [MemTrivializationAtlas t'] (v : V₁),
        ContMDiffOn (IG₁.prod 𝓘(ℝ, CoordinateSpace n₁)) 𝓘(ℝ, V₁) ∞
          (fun p : G₁ × M₁ ↦ t'.continuousLinearMapAt ℂ (u₁ p.1 p.2) (B₁ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ u₁ p.1 p.2 ∈ t'.baseSet})
    (hD₀ : ∀ (t : Trivialization W₀ (π W₀ Y₀)) [MemTrivializationAtlas t]
      (t' : Trivialization W₀ (π W₀ Y₀)) [MemTrivializationAtlas t'] (w : W₀),
        ContMDiffOn (IG₂.prod 𝓘(ℝ, CoordinateSpace n₂)) 𝓘(ℝ, W₀) ∞
          (fun p : G₂ × M₂ ↦ t'.continuousLinearMapAt ℂ (u₂ p.1 p.2) (D₀ p.1 p.2 (t.symmL ℂ p.2 w)))
          {p | p.2 ∈ t.baseSet ∧ u₂ p.1 p.2 ∈ t'.baseSet})
    (hD₁ : ∀ (t : Trivialization W₁ (π W₁ Y₁)) [MemTrivializationAtlas t]
      (t' : Trivialization W₁ (π W₁ Y₁)) [MemTrivializationAtlas t'] (w : W₁),
        ContMDiffOn (IG₂.prod 𝓘(ℝ, CoordinateSpace n₂)) 𝓘(ℝ, W₁) ∞
          (fun p : G₂ × M₂ ↦ t'.continuousLinearMapAt ℂ (u₂ p.1 p.2) (D₁ p.1 p.2 (t.symmL ℂ p.2 w)))
          {p | p.2 ∈ t.baseSet ∧ u₂ p.1 p.2 ∈ t'.baseSet})
    (t : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (π _ (ExternalTensor ℂ X₀ Y₀ ×ᵇ ExternalTensor ℂ X₁ Y₁))) [MemTrivializationAtlas t]
    (t' : Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (π _ (ExternalTensor ℂ X₀ Y₀ ×ᵇ ExternalTensor ℂ X₁ Y₁))) [MemTrivializationAtlas t']
    (w : ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁) :
    ContMDiffOn ((IG₁.prod IG₂).prod 𝓘(ℝ, CoordinateSpace (n₁ + n₂)))
      𝓘(ℝ, ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁) ∞
      (fun p : (G₁ × G₂) × (M₁ × M₂) ↦
        t'.continuousLinearMapAt ℂ (u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2)
          ((ExternalTensor.mapL (p := p.2) (q := (u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2)) (B₀ p.1.1 p.2.1)
              (D₀ p.1.2 p.2.2)).prodMap
            (ExternalTensor.mapL (p := p.2) (q := (u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2))
              (B₁ p.1.1 p.2.1) (D₁ p.1.2 p.2.2))
            (t.symmL ℂ p.2 w)))
      {p | p.2 ∈ t.baseSet ∧ (u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2) ∈ t'.baseSet} :=
  Bundle.Prod.contMDiffOn_continuousLinearMapAt_prodMap_symmL
    (a := fun p : (G₁ × G₂) × (M₁ × M₂) ↦ p.2)
    (c := fun p ↦ ((u₁ p.1.1 p.2.1, u₂ p.1.2 p.2.2) : M₁ × M₂))
    (fun e _ e' _ v ↦
      ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod' hB₀ hD₀ e e' v)
    (fun e _ e' _ v ↦
      ExternalTensor.contMDiffOn_continuousLinearMapAt_mapL_symmL_prod' hB₁ hD₁ e e' v)
    t t' w

end Smooth

/-! ### The equivariant quantization -/

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [CompactSpace M₁]
  [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [CompactSpace M₂] [NeZero (n₁ + n₂)]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℂ V₀ E₀] [VectorBundle ℝ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℂ V₁ E₁] [VectorBundle ℝ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℂ W₀ F₀] [VectorBundle ℝ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℂ W₁ F₁] [VectorBundle ℝ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)]
  {EG₁ : Type*} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
  {HG₁ : Type*} [TopologicalSpace HG₁] {IG₁ : ModelWithCorners ℝ EG₁ HG₁} [IG₁.Boundaryless]
  {G₁ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [ChartedSpace HG₁ G₁]
  [T2Space G₁] [IsManifold IG₁ ∞ G₁] [CompactSpace G₁] [MulAction G₁ M₁]
  {EG₂ : Type*} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
  {HG₂ : Type*} [TopologicalSpace HG₂] {IG₂ : ModelWithCorners ℝ EG₂ HG₂} [IG₂.Boundaryless]
  {G₂ : Type*} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [ChartedSpace HG₂ G₂]
  [T2Space G₂] [IsManifold IG₂ ∞ G₂] [CompactSpace G₂] [MulAction G₂ M₂]

omit [CompactSpace M₁] [CompactSpace M₂] [NeZero (n₁ + n₂)] in
/-- `A_χ(a, a†, b, b†)` is a smooth homogeneous symbol between the two direct sums. This is
`TauCeti.sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols`
for the real smooth structures of the external tensor products restricted from their complex ones;
the statement does not involve these structures. -/
private theorem mem_sectionHomogeneousCotangentSymbols_sectionExternalProductCotangentSymbol_adjoint
    (χ : ConicCutoff) {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {k m : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
    (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁) :
    sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) ∈
      sectionHomogeneousCotangentSymbols (n₁ + n₂)
        (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₁ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₁) (ExternalTensor ℂ E₁ F₁)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁)
      𝓘(ℝ, CoordinateSpace (n₁ + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  exact sectionExternalProductCotangentSymbol_adjoint_mem_sectionHomogeneousCotangentSymbols χ q₁ q₂
    a b hk hq₁ hq₂ hq₁pos hq₂pos ha hb hE₀ hE₁ hF₀ hF₁

section Quantization

variable {ρ₁ : G₁ →* (M₁ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₁), 𝓘(ℝ, CoordinateSpace n₁)⟯ M₁)}
  {ρ₂ : G₂ →* (M₂ ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n₂), 𝓘(ℝ, CoordinateSpace n₂)⟯ M₂)}
  (hρ₁ : ContMDiff (IG₁.prod 𝓘(ℝ, CoordinateSpace n₁)) 𝓘(ℝ, CoordinateSpace n₁) ∞
    fun p : G₁ × M₁ ↦ (ρ₁ p.1).symm p.2)
  (hρ₂ : ContMDiff (IG₂.prod 𝓘(ℝ, CoordinateSpace n₂)) 𝓘(ℝ, CoordinateSpace n₂) ∞
    fun p : G₂ × M₂ ↦ (ρ₂ p.1).symm p.2)
  (hρ₁G : ∀ g x, (ρ₁ g).symm x = g⁻¹ • x) (hρ₂G : ∀ h y, (ρ₂ h).symm y = h⁻¹ • y)
  (Φ₀ : IsometricBundleAction ℂ V₀ E₀ G₁) (Φ₁ : IsometricBundleAction ℂ V₁ E₁ G₁)
  (Ψ₀ : IsometricBundleAction ℂ W₀ F₀ G₂) (Ψ₁ : IsometricBundleAction ℂ W₁ F₁ G₂)
  {A₀ : ∀ g x, E₀ ((ρ₁ g).symm x) →L[ℂ] E₀ x} {B₀ : ∀ g x, E₀ x →L[ℂ] E₀ ((ρ₁ g).symm x)}
  {A₁ : ∀ g x, E₁ ((ρ₁ g).symm x) →L[ℂ] E₁ x} {B₁ : ∀ g x, E₁ x →L[ℂ] E₁ ((ρ₁ g).symm x)}
  {C₀ : ∀ h y, F₀ ((ρ₂ h).symm y) →L[ℂ] F₀ y} {D₀ : ∀ h y, F₀ y →L[ℂ] F₀ ((ρ₂ h).symm y)}
  {C₁ : ∀ h y, F₁ ((ρ₂ h).symm y) →L[ℂ] F₁ y} {D₁ : ∀ h y, F₁ y →L[ℂ] F₁ ((ρ₂ h).symm y)}
  (hA₀ : ∀ g (s : ∀ x, E₀ x) x, A₀ g x (s ((ρ₁ g).symm x)) = Φ₀ g x (s (g⁻¹ • x)))
  (hA₁ : ∀ g (s : ∀ x, E₁ x) x, A₁ g x (s ((ρ₁ g).symm x)) = Φ₁ g x (s (g⁻¹ • x)))
  (hC₀ : ∀ h (s : ∀ y, F₀ y) y, C₀ h y (s ((ρ₂ h).symm y)) = Ψ₀ h y (s (h⁻¹ • y)))
  (hC₁ : ∀ h (s : ∀ y, F₁ y) y, C₁ h y (s ((ρ₂ h).symm y)) = Ψ₁ h y (s (h⁻¹ • y)))
  (hB₀ : ∀ g (s : ∀ x, E₀ x) x,
    B₀ g x (s x) = Φ₀ g⁻¹ ((ρ₁ g).symm x) (s (g⁻¹⁻¹ • (ρ₁ g).symm x)))
  (hB₁ : ∀ g (s : ∀ x, E₁ x) x,
    B₁ g x (s x) = Φ₁ g⁻¹ ((ρ₁ g).symm x) (s (g⁻¹⁻¹ • (ρ₁ g).symm x)))
  (hD₀ : ∀ h (s : ∀ y, F₀ y) y,
    D₀ h y (s y) = Ψ₀ h⁻¹ ((ρ₂ h).symm y) (s (h⁻¹⁻¹ • (ρ₂ h).symm y)))
  (hD₁ : ∀ h (s : ∀ y, F₁ y) y,
    D₁ h y (s y) = Ψ₁ h⁻¹ ((ρ₂ h).symm y) (s (h⁻¹⁻¹ • (ρ₂ h).symm y)))
  (hA₀s : ∀ (t : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t]
    (t' : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t'] (v : V₀),
      ContMDiffOn (IG₁.prod 𝓘(ℝ, CoordinateSpace n₁)) 𝓘(ℝ, V₀) ∞
        (fun p : G₁ × M₁ ↦ t'.continuousLinearMapAt ℂ p.2
          (A₀ p.1 p.2 (t.symmL ℂ ((ρ₁ p.1).symm p.2) v)))
        {p | p.2 ∈ t'.baseSet ∧ (ρ₁ p.1).symm p.2 ∈ t.baseSet})
  (hA₁s : ∀ (t : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t]
    (t' : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t'] (v : V₁),
      ContMDiffOn (IG₁.prod 𝓘(ℝ, CoordinateSpace n₁)) 𝓘(ℝ, V₁) ∞
        (fun p : G₁ × M₁ ↦ t'.continuousLinearMapAt ℂ p.2
          (A₁ p.1 p.2 (t.symmL ℂ ((ρ₁ p.1).symm p.2) v)))
        {p | p.2 ∈ t'.baseSet ∧ (ρ₁ p.1).symm p.2 ∈ t.baseSet})
  (hC₀s : ∀ (t : Trivialization W₀ (π W₀ F₀)) [MemTrivializationAtlas t]
    (t' : Trivialization W₀ (π W₀ F₀)) [MemTrivializationAtlas t'] (w : W₀),
      ContMDiffOn (IG₂.prod 𝓘(ℝ, CoordinateSpace n₂)) 𝓘(ℝ, W₀) ∞
        (fun p : G₂ × M₂ ↦ t'.continuousLinearMapAt ℂ p.2
          (C₀ p.1 p.2 (t.symmL ℂ ((ρ₂ p.1).symm p.2) w)))
        {p | p.2 ∈ t'.baseSet ∧ (ρ₂ p.1).symm p.2 ∈ t.baseSet})
  (hC₁s : ∀ (t : Trivialization W₁ (π W₁ F₁)) [MemTrivializationAtlas t]
    (t' : Trivialization W₁ (π W₁ F₁)) [MemTrivializationAtlas t'] (w : W₁),
      ContMDiffOn (IG₂.prod 𝓘(ℝ, CoordinateSpace n₂)) 𝓘(ℝ, W₁) ∞
        (fun p : G₂ × M₂ ↦ t'.continuousLinearMapAt ℂ p.2
          (C₁ p.1 p.2 (t.symmL ℂ ((ρ₂ p.1).symm p.2) w)))
        {p | p.2 ∈ t'.baseSet ∧ (ρ₂ p.1).symm p.2 ∈ t.baseSet})
  (hB₀s : ∀ (t : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t]
    (t' : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t'] (v : V₀),
      ContMDiffOn (IG₁.prod 𝓘(ℝ, CoordinateSpace n₁)) 𝓘(ℝ, V₀) ∞
        (fun p : G₁ × M₁ ↦ t'.continuousLinearMapAt ℂ ((ρ₁ p.1).symm p.2)
          (B₀ p.1 p.2 (t.symmL ℂ p.2 v)))
        {p | p.2 ∈ t.baseSet ∧ (ρ₁ p.1).symm p.2 ∈ t'.baseSet})
  (hB₁s : ∀ (t : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t]
    (t' : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t'] (v : V₁),
      ContMDiffOn (IG₁.prod 𝓘(ℝ, CoordinateSpace n₁)) 𝓘(ℝ, V₁) ∞
        (fun p : G₁ × M₁ ↦ t'.continuousLinearMapAt ℂ ((ρ₁ p.1).symm p.2)
          (B₁ p.1 p.2 (t.symmL ℂ p.2 v)))
        {p | p.2 ∈ t.baseSet ∧ (ρ₁ p.1).symm p.2 ∈ t'.baseSet})
  (hD₀s : ∀ (t : Trivialization W₀ (π W₀ F₀)) [MemTrivializationAtlas t]
    (t' : Trivialization W₀ (π W₀ F₀)) [MemTrivializationAtlas t'] (w : W₀),
      ContMDiffOn (IG₂.prod 𝓘(ℝ, CoordinateSpace n₂)) 𝓘(ℝ, W₀) ∞
        (fun p : G₂ × M₂ ↦ t'.continuousLinearMapAt ℂ ((ρ₂ p.1).symm p.2)
          (D₀ p.1 p.2 (t.symmL ℂ p.2 w)))
        {p | p.2 ∈ t.baseSet ∧ (ρ₂ p.1).symm p.2 ∈ t'.baseSet})
  (hD₁s : ∀ (t : Trivialization W₁ (π W₁ F₁)) [MemTrivializationAtlas t]
    (t' : Trivialization W₁ (π W₁ F₁)) [MemTrivializationAtlas t'] (w : W₁),
      ContMDiffOn (IG₂.prod 𝓘(ℝ, CoordinateSpace n₂)) 𝓘(ℝ, W₁) ∞
        (fun p : G₂ × M₂ ↦ t'.continuousLinearMapAt ℂ ((ρ₂ p.1).symm p.2)
          (D₁ p.1 p.2 (t.symmL ℂ p.2 w)))
        {p | p.2 ∈ t.baseSet ∧ (ρ₂ p.1).symm p.2 ∈ t'.baseSet})
  (χ : ConicCutoff) {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
  {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
  {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
  {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
  {k m : ℝ} (hk : 0 < k)
  (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
  (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
  (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
  (ha : a ∈ sectionHomogeneousCotangentSymbols n₁ V₀ E₀ V₁ E₁ m)
  (hb : b ∈ sectionHomogeneousCotangentSymbols n₂ W₀ F₀ W₁ F₁ m)
  (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
  (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
  (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
  (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁)
  (hainv : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) u,
    A₁ g x (a ((ρ₁ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) (ρ₁ g)
        ((ρ₁ g).symm x)))
      (B₀ g x u)) = a x ξ u)
  (hbinv : ∀ h y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) w,
    C₁ h y (b ((ρ₂ h).symm y)
      (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) (ρ₂ h)
        ((ρ₂ h).symm y)))
      (D₀ h y w)) = b y η w)
  (hq₁inv : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ), q₁ ((ρ₁ g).symm x)
    (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁) (ρ₁ g)
      ((ρ₁ g).symm x))) = q₁ x ξ)
  (hq₂inv : ∀ h y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ), q₂ ((ρ₂ h).symm y)
    (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂) (ρ₂ h)
      ((ρ₂ h).symm y))) = q₂ y η)

omit [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [CompactSpace M₁] [T2Space M₂]
  [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [CompactSpace M₂] [NeZero (n₁ + n₂)]
  [∀ x, FiniteDimensional ℂ (E₀ x)] [VectorBundle ℝ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  [∀ x, FiniteDimensional ℂ (E₁ x)] [VectorBundle ℝ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)] [∀ y, FiniteDimensional ℂ (F₀ y)]
  [VectorBundle ℝ W₀ F₀] [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  [∀ y, FiniteDimensional ℂ (F₁ y)] [VectorBundle ℝ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)] [FiniteDimensional ℝ EG₁]
  [IG₁.Boundaryless] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [ChartedSpace HG₁ G₁]
  [T2Space G₁] [IsManifold IG₁ ∞ G₁] [CompactSpace G₁] [FiniteDimensional ℝ EG₂]
  [IG₂.Boundaryless] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [ChartedSpace HG₂ G₂]
  [T2Space G₂] [IsManifold IG₂ ∞ G₂] [CompactSpace G₂] in
include hρ₁G hρ₂G hA₀ hA₁ hC₀ hC₁ hB₀ hB₁ hD₀ hD₁ hainv hbinv hq₁inv hq₂inv in
/-- The invariance of `A_χ(a, a†, b, b†)` under `(g, h) ∈ G₁ × G₂`
(`TauCeti.prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean`),
read through the tensor products of the fibre maps of the factor actions. -/
private theorem prodMap_mapL_sectionExternalProductCotangentSymbol_adjoint (g : G₁ × G₂)
    (p : M₁ × M₂) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ)
    (w : (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :
    (ExternalTensor.mapL (p := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2)) (q := p) (A₁ g.1 p.1)
        (C₀ g.2 p.2)).prodMap
        (ExternalTensor.mapL (p := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2)) (q := p) (A₀ g.1 p.1)
          (C₁ g.2 p.2))
        (sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) (((ρ₁ g.1).prodCongrProdEuclidean (ρ₂ g.2)).symm p)
          (ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) 𝓘(ℝ, CoordinateSpace (n₁ + n₂))
            ((ρ₁ g.1).prodCongrProdEuclidean (ρ₂ g.2))
            (((ρ₁ g.1).prodCongrProdEuclidean (ρ₂ g.2)).symm p)))
          ((ExternalTensor.mapL (p := p) (q := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2))
            (B₀ g.1 p.1) (D₀ g.2 p.2)).prodMap
            (ExternalTensor.mapL (p := p) (q := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2))
              (B₁ g.1 p.1) (D₁ g.2 p.2)) w)) =
      sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
        (sectionSymbolAdjoint W₀ W₁ b) p ζ w := by
  -- The fibre maps of the factors are inverse and adjoint to each other, since they move sections
  -- as the isometric actions do.
  have h := prodMap_sectionExternalProductCotangentSymbol_adjoint_prodMap_prodCongrProdEuclidean
    (V₀ := V₀) (V₁ := V₁) (W₀ := W₀) (W₁ := W₁) χ q₁ q₂ a b (ρ₁ g.1) (ρ₂ g.2)
    (fun x ↦ A₀ g.1 x) (fun x ↦ B₀ g.1 x) (fun x ↦ A₁ g.1 x) (fun x ↦ B₁ g.1 x)
    (fun y ↦ C₀ g.2 y) (fun y ↦ D₀ g.2 y) (fun y ↦ C₁ g.2 y) (fun y ↦ D₁ g.2 y)
    (apply_apply_eq_of_forall_section Φ₀ hA₀ hB₀ g.1)
    (apply_apply_eq_of_forall_section Φ₁ hA₁ hB₁ g.1)
    (apply_apply_eq_of_forall_section Ψ₀ hC₀ hD₀ g.2)
    (apply_apply_eq_of_forall_section Ψ₁ hC₁ hD₁ g.2)
    (inner_apply_eq_inner_apply_of_forall_section Φ₀ hρ₁G hA₀ hB₀ g.1)
    (inner_apply_eq_inner_apply_of_forall_section Φ₁ hρ₁G hA₁ hB₁ g.1)
    (inner_apply_eq_inner_apply_of_forall_section Ψ₀ hρ₂G hC₀ hD₀ g.2)
    (inner_apply_eq_inner_apply_of_forall_section Ψ₁ hρ₂G hC₁ hD₁ g.2)
    (hainv g.1) (hbinv g.2) (hq₁inv g.1) (hq₂inv g.2) p ζ w
  -- Read the tensor products of the fibre maps through the underlying linear maps.
  refine (prodMap_mapL_apply (p := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2)) (q := p) (A₁ g.1 p.1)
    (C₀ g.2 p.2) (A₀ g.1 p.1) (C₁ g.2 p.2) _).trans ?_
  rw [prodMap_mapL_apply (p := p) (q := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2)) (B₀ g.1 p.1)
    (D₀ g.2 p.2) (B₁ g.1 p.1) (D₁ g.2 p.2) w]
  exact h

-- The real smooth structures of the two direct sums are hypotheses, for the real structures of
-- the fibres of the external tensor products restricted from their complex normed structures.
-- Instance search finds the real structure of such a fibre through the tensor product of modules
-- instead, which is not reducibly the restriction of scalars that the averaging theorems use.
variable
  [(letI : ∀ p, Module ℝ ((ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :=
      fun _ ↦ NormedSpace.complexToReal.toModule
    VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁))]
  [(letI : ∀ p, Module ℝ ((ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :=
      fun _ ↦ NormedSpace.complexToReal.toModule
    ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)))]
  [(letI : ∀ p, Module ℝ ((ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p) :=
      fun _ ↦ NormedSpace.complexToReal.toModule
    VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁))]
  [(letI : ∀ p, Module ℝ ((ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p) :=
      fun _ ↦ NormedSpace.complexToReal.toModule
    ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) 𝓘(ℝ, CoordinateSpace (n₁ + n₂)))]

include hρ₁ hρ₂ hρ₁G hρ₂G hA₀ hA₁ hC₀ hC₁ hB₀ hB₁ hD₀ hD₁ hA₀s hA₁s hC₀s hC₁s hB₀s hB₁s hD₀s hD₁s hk
  hq₁ hq₂ hq₁pos hq₂pos ha hb hE₀ hE₁ hF₀ hF₁ hainv hbinv hq₁inv hq₂inv

/-- The Haar average of a quantization of `A_χ(a, a†, b, b†)` over `G₁ × G₂`: an equivariant
classical operator with principal symbol `A_χ(a, a†, b, b†)`, in the setting of
`exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_and_apply_eq`. -/
private theorem
    exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_externalProduct :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
    letI : ∀ p, Module ℝ ((ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :=
      fun _ ↦ NormedSpace.complexToReal.toModule
    letI : ∀ p, Module ℝ ((ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p) :=
      fun _ ↦ NormedSpace.complexToReal.toModule
    (∀ (g : G₁ × G₂) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁⟯,
        ∀ p, v p = (Φ₀.externalTensor Ψ₀).prod (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
    ∃ P ∈ sectionClassicalPseudodifferentialOperators
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (E := ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (F := ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m,
      sectionClassicalPrincipalSymbol m P =
          sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
            (sectionSymbolAdjoint W₀ W₁ b) ∧
        ∀ (g : G₁ × G₂) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁⟯),
          (∀ p, v p = (Φ₀.externalTensor Ψ₀).prod (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
            ∀ p, P v p = (Φ₁.externalTensor Ψ₀).prod (Φ₀.externalTensor Ψ₁) g p
              (P u (g⁻¹ • p)) := by
  intro hmove
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  -- Move sections of the source by `g⁻¹`, as the averaging theorem asks.
  choose σ hσ using fun g u ↦ hmove g⁻¹ u
  have hs := mem_sectionHomogeneousCotangentSymbols_sectionExternalProductCotangentSymbol_adjoint χ
    hk hq₁ hq₂ hq₁pos hq₂pos ha hb hE₀ hE₁ hF₀ hF₁
  obtain ⟨Q, hQ, hQs, hQG⟩ := exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq
    (IG := IG₁.prod IG₂)
    (ρ := (Diffeomorph.prodCongrProdEuclideanHom ℝ n₁ n₂ M₁ M₂ ∞).comp (ρ₁.prodMap ρ₂))
    (Φ := fun g p ↦ (ExternalTensor.mapL (p := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2)) (q := p)
        (A₁ g.1 p.1) (C₀ g.2 p.2)).prodMap
      (ExternalTensor.mapL (p := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2)) (q := p)
        (A₀ g.1 p.1) (C₁ g.2 p.2)))
    (Ψ := fun g p ↦ (ExternalTensor.mapL (p := p) (q := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2))
        (B₀ g.1 p.1) (D₀ g.2 p.2)).prodMap
      (ExternalTensor.mapL (p := p) (q := ((ρ₁ g.1).symm p.1, (ρ₂ g.2).symm p.2))
        (B₁ g.1 p.1) (D₁ g.2 p.2)))
    (Φa := (Φ₀.externalTensor Ψ₀).prod (Φ₁.externalTensor Ψ₁))
    (Ψa := (Φ₁.externalTensor Ψ₀).prod (Φ₀.externalTensor Ψ₁)) (m := m) (σ := σ)
    (contMDiff_prodMk_uncurry_prodEuclideanChartedSpace (u := fun g x ↦ (ρ₁ g).symm x)
      (u' := fun h y ↦ (ρ₂ h).symm y) hρ₁ hρ₂)
    (fun t _ t' _ w ↦ contMDiffOn_continuousLinearMapAt_prodMap_mapL_symmL
      (u₁ := fun g x ↦ (ρ₁ g).symm x) (u₂ := fun h y ↦ (ρ₂ h).symm y) hA₁s hA₀s hC₀s hC₁s t t' w)
    (fun t _ t' _ w ↦ contMDiffOn_continuousLinearMapAt_prodMap_mapL_symmL'
      (u₁ := fun g x ↦ (ρ₁ g).symm x) (u₂ := fun h y ↦ (ρ₂ h).symm y) hB₀s hB₁s hD₀s hD₁s t t' w)
    (fun g u p ↦ by
      rw [hσ]
      exact (prodMap_mapL_apply_eq_prod_externalTensor_inv_apply Φ₀ Φ₁ Ψ₀ Ψ₁ hρ₁G hρ₂G hB₀ hB₁
        hD₀ hD₁ g p u).symm)
    (fun g t p ↦ prodMap_mapL_apply_eq_prod_externalTensor_apply Φ₁ Φ₀ Ψ₀ Ψ₁ hρ₁G hρ₂G hA₁ hA₀ hC₀
      hC₁ g p t)
    hσ hs
    (prodMap_mapL_sectionExternalProductCotangentSymbol_adjoint hρ₁G hρ₂G Φ₀ Φ₁ Ψ₀ Ψ₁ hA₀ hA₁ hC₀
      hC₁ hB₀ hB₁ hD₀ hD₁ χ hainv hbinv hq₁inv hq₂inv)
  exact ⟨Q, hQ, hQs, hQG⟩

/-- **Equivariant quantization of the cut-off external product.** Let compact groups `G₁`, `G₂`,
boundaryless manifolds such as compact Lie groups, act on the compact manifolds `M₁`, `M₂` by
diffeomorphisms `ρ₁ g`, `ρ₂ h` with `(ρ₁ g)⁻¹ x = g⁻¹ • x` and `(ρ₂ h)⁻¹ y = h⁻¹ • y`, smooth
jointly in the group element and the point, and on the Hermitian bundles `E₀`, `E₁` over `M₁` and
`F₀`, `F₁` over `M₂` by isometric actions `Φ₀`, `Φ₁`, `Ψ₀`, `Ψ₁`. Read each of these through fibre
maps `A_X g x : X((ρ g)⁻¹ x) → X x` and `B_X g x : X x → X((ρ g)⁻¹ x)` that move sections as the
action of `g`, respectively of `g⁻¹`, does, and that are smooth in trivializations jointly in
`(g, x)`.

Let `a : E₀ → E₁` and `b : F₀ → F₁` be smooth homogeneous symbols of degree `m`, bijective at
nonzero covectors, and `q₁`, `q₂` smooth positively homogeneous functions of a common degree
`k > 0`, positive at nonzero covectors, all invariant under the actions. Suppose `G₁ × G₂` moves
smooth sections of `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to smooth sections. Then there is an elliptic classical
pseudodifferential operator `P` of order `m` from `Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁)` to
`Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)` on `M₁ × M₂` whose principal symbol is the cut-off external product
`A_χ(a, a†, b, b†)` and which commutes with the action of `G₁ × G₂`: if
`v p = (g • u)(p)` for all `p`, then `P v p = (g • P u)(p)`, for the actions
`(Φ₀ ⊗ Ψ₀) ⊕ (Φ₁ ⊗ Ψ₁)` on the source and `(Φ₁ ⊗ Ψ₀) ⊕ (Φ₀ ⊗ Ψ₁)` on the target. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_sectionExternalProductCotangentSymbol_and_apply_eq
    (ha' : ∀ x ξ, ξ ≠ 0 → Bijective (a x ξ)) (hb' : ∀ y η, η ≠ 0 → Bijective (b y η)) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
    letI : ∀ p, Module ℝ ((ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁) p) :=
      fun _ ↦ NormedSpace.complexToReal.toModule
    letI : ∀ p, Module ℝ ((ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) p) :=
      fun _ ↦ NormedSpace.complexToReal.toModule
    (∀ (g : G₁ × G₂) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁⟯,
        ∀ p, v p = (Φ₀.externalTensor Ψ₀).prod (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
    ∃ P ∈ sectionClassicalPseudodifferentialOperators
        (V := ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
        (E := ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁)
        (W := ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (F := ExternalTensor ℂ E₁ F₀ ×ᵇ ExternalTensor ℂ E₀ F₁) m,
      sectionClassicalPrincipalSymbol m P =
          sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
            (sectionSymbolAdjoint W₀ W₁ b) ∧
        IsSectionClassicalElliptic m P ∧
        ∀ (g : G₁ × G₂) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            ExternalTensor ℂ E₀ F₀ ×ᵇ ExternalTensor ℂ E₁ F₁⟯),
          (∀ p, v p = (Φ₀.externalTensor Ψ₀).prod (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
            ∀ p, P v p = (Φ₁.externalTensor Ψ₀).prod (Φ₀.externalTensor Ψ₁) g p
              (P u (g⁻¹ • p)) := by
  intro hmove
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n₁) (m := n₂) (M := M₁) (N := M₂) ∞
  obtain ⟨P, hP, hPs, hPG⟩ :=
    exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_externalProduct
      hρ₁ hρ₂ hρ₁G hρ₂G Φ₀ Φ₁ Ψ₀ Ψ₁ hA₀ hA₁ hC₀ hC₁ hB₀ hB₁ hD₀ hD₁ hA₀s hA₁s hC₀s hC₁s hB₀s hB₁s
      hD₀s hD₁s χ hk hq₁ hq₂ hq₁pos hq₂pos ha hb hE₀ hE₁ hF₀ hF₁ hainv hbinv hq₁inv hq₂inv hmove
  refine ⟨P, hP, hPs, isSectionClassicalElliptic_iff.2 fun p ↦
    isSectionClassicalEllipticAt_iff.2 fun ζ hζ ↦ ?_, hPG⟩
  rw [hPs]
  exact bijective_sectionExternalProductCotangentSymbol_adjoint χ q₁ q₂ a b
    (fun x ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁).1 x))
    (fun y ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂).1 y))
    hq₁pos hq₂pos ha' hb' hζ

end Quantization

end TauCeti
