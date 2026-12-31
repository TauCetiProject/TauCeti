/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Prod
public import TauCeti.Topology.FiberBundle.Principal.Tensor
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp

/-!
# Transition cocycles of inverses and tensor products of smooth principal bundles

Let `A` be a commutative Lie group and `P`, `Q` smooth principal `A`-bundles. The inverse
`P⁻¹ = P ×_{a ↦ a⁻¹} A` and the tensor product `P ⊗ Q = (P ×_B Q) ×_{(a, b) ↦ a b} A`
(`TauCeti.PrincipalBundle.Inverse`, `TauCeti.PrincipalBundle.Tensor`) are smooth principal
`A`-bundles (`TauCeti.PrincipalBundle.Inverse.contMDiffFiberBundle`,
`TauCeti.PrincipalBundle.Tensor.contMDiffFiberBundle`), since inversion and multiplication are
smooth homomorphisms of `A`. The canonical maps `(p, q) ↦ p ⊗ q` and `p ↦ [p, 1]` to the tensor
product and the inverse are smooth (`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_tensorMk`,
`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_inl_inverse`), and so is the canonical equivalence
`P ⊗ (P ⊗ Q⁻¹)⁻¹ ≃ Q`
(`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_tensorInverseTensorInverseEquiv`).

In the nonabelian Čech `H¹` of a cover, which is a commutative group for commutative `A`
(`TauCeti.NonabelianCechH1.instCommGroup`), the class of the transition cocycle of `P⁻¹` is the
inverse of that of `P` (`TauCeti.NonabelianCechH1.mk_coordChange_inverse`), and the class of the
transition cocycle of `P ⊗ Q` is the product of those of `P` and `Q`
(`TauCeti.NonabelianCechH1.mk_coordChange_tensor`). Both follow from the description of the class
of an extension as a pushforward (`TauCeti.NonabelianCechH1.mk_coordChange_extend`): the
transition functions of the fibre product `P ×_B Q` are the pairs of those of `P` and `Q`
(`TauCeti.PrincipalBundle.FiberProd.coordChange_trivializationAt`), and multiplication sends them
to their product.

For `A = U(1)` these are the cocycle forms of `c₁(L*) = −c₁(L)` and `c₁(L ⊗ L') = c₁(L) + c₁(L')`
for the associated complex lines.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 6, §§2–3.
* P. Griffiths, J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1 (the
  transition functions of the dual and of the tensor product of line bundles).
-/

public section

open Bundle Set TauCeti.PrincipalBundle
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ∞ω} {𝕜 B A ι : Type*} [NontriviallyNormedField 𝕜]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace 𝕜 EA] [TopologicalSpace HA]
  {IA : ModelWithCorners 𝕜 EA HA}
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [ChartedSpace HA A] [LieGroup IA n A]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace A P)] [∀ b, TopologicalSpace (P b)] [FiberBundle A P]
  [∀ b, MulAction Aᵐᵒᵖ (P b)] [PrincipalBundle A P] [ContMDiffFiberBundle n A P IB IA]
  [TopologicalSpace (TotalSpace A Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle A Q]
  [∀ b, MulAction Aᵐᵒᵖ (Q b)] [PrincipalBundle A Q] [ContMDiffFiberBundle n A Q IB IA]

namespace PrincipalBundle

/-- The inverse of a `C^n` principal bundle with commutative Lie structure group is a `C^n`
principal bundle. -/
instance Inverse.contMDiffFiberBundle : ContMDiffFiberBundle n A (Inverse A P) IB IA :=
  Extend.contMDiffFiberBundle IA (contMDiff_inv IA n)

/-- The tensor product of two `C^n` principal bundles with commutative Lie structure group is a
`C^n` principal bundle. -/
instance Tensor.contMDiffFiberBundle : ContMDiffFiberBundle n A (Tensor A P Q) IB IA :=
  Extend.contMDiffFiberBundle (IA.prod IA) (contMDiff_mul IA n)

omit [ContMDiffFiberBundle n A P IB IA] [ContMDiffFiberBundle n A Q IB IA] in
/-- The map `(p, q) ↦ p ⊗ q` from the fibre product to the tensor product is `C^n`. -/
theorem contMDiff_fiberwiseMap_tensorMk :
    ContMDiff (IB.prod (IA.prod IA)) (IB.prod IA) n
      (ManifoldTotalSpace.fiberwiseMap (F := A × A) (F' := A)
        fun b (z : FiberProd P Q b) ↦ Tensor.mk A z.fst z.snd) := by
  simp only [Tensor.mk_def]
  exact Extend.contMDiff_fiberwiseMap_inl (P := FiberProd P Q) _ (contMDiff_mul IA n)

omit [ContMDiffFiberBundle n A P IB IA] in
/-- The map `p ↦ [p, 1]` to the inverse bundle is `C^n`. -/
theorem contMDiff_fiberwiseMap_inl_inverse :
    ContMDiff (IB.prod IA) (IB.prod IA) n
      (ManifoldTotalSpace.fiberwiseMap (F := A) (F' := A) fun b (p : P b) ↦
        Extend.inl (ContinuousMonoidHom.inv A : A →* A)
          (map_continuous (ContinuousMonoidHom.inv A)) p) :=
  Extend.contMDiff_fiberwiseMap_inl _ (contMDiff_inv IA n)

omit [ContMDiffFiberBundle n A P IB IA] [ContMDiffFiberBundle n A Q IB IA] in
/-- **The equivalence `P ⊗ (P ⊗ Q⁻¹)⁻¹ ≃ Q` is `C^n`** for principal bundles with commutative Lie
structure group. -/
theorem contMDiff_fiberwiseMap_tensorInverseTensorInverseEquiv :
    ContMDiff (IB.prod IA) (IB.prod IA) n
      (ManifoldTotalSpace.fiberwiseMap (F := A) (F' := A) fun b ↦
        (tensorInverseTensorInverseEquiv (G := A) P Q).toEquiv b) := by
  -- The equivalence sends the image of the `C^n` map `(p, q) ↦ p ⊗ [p ⊗ [q, 1], 1]` to `q`.
  have hfst := FiberProd.contMDiff_fiberwiseMap_fst (n := n) (IB := IB) (IG := IA) (IH := IA)
    (G := A) (H := A) (P := P) (Q := Q)
  have hsnd := FiberProd.contMDiff_fiberwiseMap_snd (n := n) (IB := IB) (IG := IA) (IH := IA)
    (G := A) (H := A) (P := P) (Q := Q)
  have hinner := contMDiff_fiberwiseMap_tensorMk.fiberwiseMap_comp
    (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
      ⟨hfst, contMDiff_fiberwiseMap_inl_inverse.fiberwiseMap_comp hsnd⟩)
  have houter := contMDiff_fiberwiseMap_tensorMk.fiberwiseMap_comp
    (FiberProd.contMDiff_fiberwiseMap_mk_iff.2
      ⟨hfst, contMDiff_fiberwiseMap_inl_inverse.fiberwiseMap_comp hinner⟩)
  refine contMDiff_fiberwiseMap_of_comp contMDiff_id
    (fun b q g ↦ (tensorInverseTensorInverseEquiv P Q).map_smul b q g) houter ?_
  convert hsnd using 2
  funext b z
  exact tensorInverseTensorInverseEquiv_toEquiv_tensorMk z.fst z.snd

end PrincipalBundle

namespace NonabelianCechH1

variable {U : ι → Set B} (u : ι → B)

/-- **The transition class of the inverse bundle is the inverse class.** For trivializations of a
`C^n` principal bundle `P` with commutative Lie structure group at points `u i` whose base sets
contain the members `U i` of a cover, the class of the transition cocycle of `P⁻¹` in the
nonabelian Čech `H¹` of `U` is the inverse of the class of the transition cocycle of `P`. -/
theorem mk_coordChange_inverse (hP : ∀ i, U i ⊆ (trivializationAt A P (u i)).baseSet) :
    mk (fun i j x ↦ (trivializationAt A (Inverse A P) (u i)).coordChange
          (trivializationAt A (Inverse A P) (u j)) x 1)
        (isContMDiffGroupCocycle_coordChange IB IA n _
          fun i ↦ (hP i).trans (Extend.baseSet_trivializationAt _ _ (u i)).ge) =
      (mk (fun i j x ↦ (trivializationAt A P (u i)).coordChange (trivializationAt A P (u j)) x 1)
        (isContMDiffGroupCocycle_coordChange IB IA n _ hP))⁻¹ := by
  rw [mk_coordChange_extend u hP _ _ (contMDiff_inv IA n)]
  exact map_invMonoidHom _

/-- **The transition class of a tensor product is the product of the classes.** For
trivializations of `C^n` principal bundles `P` and `Q` with commutative Lie structure group at
points `u i` whose base sets contain the members `U i` of a cover, the class of the transition
cocycle of `P ⊗ Q` in the nonabelian Čech `H¹` of `U` is the product of the classes of the
transition cocycles of `P` and `Q`. -/
theorem mk_coordChange_tensor (hP : ∀ i, U i ⊆ (trivializationAt A P (u i)).baseSet)
    (hQ : ∀ i, U i ⊆ (trivializationAt A Q (u i)).baseSet) :
    mk (fun i j x ↦ (trivializationAt A (Tensor A P Q) (u i)).coordChange
          (trivializationAt A (Tensor A P Q) (u j)) x 1)
        (isContMDiffGroupCocycle_coordChange IB IA n _ fun i ↦
          (subset_inter (hP i) (hQ i)).trans
            (Extend.baseSet_trivializationAt (G := A × A) (P := FiberProd P Q) _ _ (u i)).ge) =
      mk (fun i j x ↦ (trivializationAt A P (u i)).coordChange (trivializationAt A P (u j)) x 1)
          (isContMDiffGroupCocycle_coordChange IB IA n _ hP) *
        mk (fun i j x ↦ (trivializationAt A Q (u i)).coordChange (trivializationAt A Q (u j)) x 1)
          (isContMDiffGroupCocycle_coordChange IB IA n _ hQ) := by
  rw [mk_coordChange_extend (P := FiberProd P Q) u (fun i ↦ subset_inter (hP i) (hQ i)) _ _
    (contMDiff_mul IA n), mk_mul]
  -- `rw [map_mk]` misses: the pushforward is along the coercion of `ContinuousMonoidHom.mul A`.
  refine (map_mk _ _ _ _).trans (mk_eq_mk_iff.2 (.of_eqOn fun i j x hx ↦ ?_))
  -- The transition function of the fibre product is the pair of transition functions, and
  -- `ContinuousMonoidHom.mul A` multiplies the two components.
  simp [FiberProd.coordChange_trivializationAt (hP i hx.1) (hQ i hx.1)]

end NonabelianCechH1

end TauCeti
