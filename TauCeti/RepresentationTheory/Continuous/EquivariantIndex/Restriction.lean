/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Restriction
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Trivial

/-!
# Restriction of the equivariant index along continuous homomorphisms

Let `T : π →ⁱL ρ` be an equivariant Fredholm operator between strongly continuous representations
of a topological monoid `G`, and let `φ : H →ₜ* G` be a continuous homomorphism. Restricting both
representations along `φ` makes `T` an `H`-equivariant Fredholm operator `T.restrict φ`, with the
same kernel and cokernel, on which `H` acts through `φ`. So the equivariant index is natural in the
group:

`ind_H (T.restrict φ) = res_φ (ind_G T)`

in the representation ring `TauCeti.contRepRing 𝕜 H`, where `TauCeti.contRepRingRes` is the
restriction homomorphism of representation rings. No injectivity of `φ` is needed. For the
inclusion of a closed subgroup this is restriction of the equivariant index to a subgroup, and for
the trivial homomorphism it is the forgetful map.

When `G` acts trivially on both spaces, the kernel and cokernel are trivial representations, so the
equivariant index is the Fredholm index `dim ker T - dim coker T` times the trivial line. Combined
with naturality, restricting the equivariant index along the trivial homomorphism `1 : H →ₜ* G`
forgets the action: it gives the Fredholm index of `T`, as a virtual trivial representation of `H`.
In particular the virtual dimension of `ind_G T` is the Fredholm index.

## Main statements

* `ContIntertwiningMap.contRepRingRes_equivariantIndex`: restricting the equivariant index along a
  continuous homomorphism gives the equivariant index of the restricted operator.
* `ContIntertwiningMap.equivariantIndex_eq_index_of_eq_trivial`: for trivial actions the
  equivariant index is the Fredholm index.
* `ContIntertwiningMap.contRepRingRes_one_equivariantIndex`: restricting along the trivial
  homomorphism forgets the action and gives the Fredholm index.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §4, for the functoriality of the equivariant index in the group.
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2, for the restriction
  homomorphisms of representation rings.
-/

public section

open ContRepresentation TauCeti

namespace ContIntertwiningMap

variable {𝕜 G H E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [Monoid H] [TopologicalSpace H] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {π : ContRepresentation 𝕜 G E}
  {ρ : ContRepresentation 𝕜 G F} (T : π →ⁱL ρ) (hT : T.toContinuousLinearMap.IsFredholm)
  (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)

/-- **Restriction of the equivariant index.** For a continuous homomorphism `φ : H →ₜ* G`,
restricting the equivariant index of a `G`-equivariant Fredholm operator `T` along `φ` gives the
equivariant index of `T` viewed as an `H`-equivariant operator through `φ`. The homomorphism need
not be injective. -/
@[simp]
theorem contRepRingRes_equivariantIndex (φ : H →ₜ* G) :
    contRepRingRes 𝕜 φ (T.equivariantIndex hT hπ hρ) =
      (T.restrict φ.toMonoidHom).equivariantIndex (by rwa [restrict_toContinuousLinearMap])
        (fun v ↦ (hπ v).comp φ.continuous) (fun w ↦ (hρ w).comp φ.continuous) := by
  have hT' : (T.restrict φ.toMonoidHom).toContinuousLinearMap.IsFredholm := by
    rwa [restrict_toContinuousLinearMap]
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  have := hT'.finite_ker
  have := hT'.isClosed_range
  have := hT'.finite_coker
  rw [equivariantIndex_def T, equivariantIndex_def (T.restrict φ.toMonoidHom), map_sub,
    contRepRingRes_of_ofContRepresentation, contRepRingRes_of_ofContRepresentation]
  -- The kernels and cokernels of `T` and of its restriction are the same spaces, with the same
  -- action of `H` through `φ`.
  congr 1
  · refine SplitK0.of_congr (ContFDRep.ofContRepresentationIso
      (LinearEquiv.ofEq _ _ (by rw [restrict_toContinuousLinearMap])) (fun h v ↦ ?_) _ _)
    ext
    simp
  · refine SplitK0.of_congr (ContFDRep.ofContRepresentationIso
      (Submodule.quotEquivOfEq _ _ (by rw [restrict_toContinuousLinearMap])) (fun h w ↦ ?_) _ _)
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp

/-- **For trivial actions the equivariant index is the Fredholm index**: when `G` acts trivially
on both spaces, `ind_G T = dim ker T - dim coker T` in the representation ring, that is, the
Fredholm index times the class of the trivial line. -/
theorem equivariantIndex_eq_index_of_eq_trivial (hπt : π = trivial 𝕜 G E)
    (hρt : ρ = trivial 𝕜 G F) :
    T.equivariantIndex hT hπ hρ = (T.toContinuousLinearMap.index : contRepRing 𝕜 G) := by
  subst hπt hρt
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  rw [equivariantIndex_def, ContinuousLinearMap.index_eq_finrank_sub,
    SplitK0.of_congr (ContFDRep.ofContRepresentationIso
      (LinearEquiv.refl 𝕜 T.toContinuousLinearMap.ker) (fun _ _ ↦ by ext; simp) _
      (continuous_trivial 𝕜 G _)),
    SplitK0.of_congr (ContFDRep.ofContRepresentationIso
      (LinearEquiv.refl 𝕜 (F ⧸ T.toContinuousLinearMap.range))
      (fun _ w ↦ by obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w; simp) _
      (continuous_trivial 𝕜 G _)),
    contRepRing_of_trivial, contRepRing_of_trivial, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast]

/-- **The forgetful map.** Restricting the equivariant index along the trivial homomorphism
`1 : H →ₜ* G` forgets the action of `G`: it gives the Fredholm index of `T`, as a virtual trivial
representation of `H`. For `H` the trivial group this is the virtual dimension of the equivariant
index. -/
theorem contRepRingRes_one_equivariantIndex :
    contRepRingRes 𝕜 (1 : H →ₜ* G) (T.equivariantIndex hT hπ hρ) =
      (T.toContinuousLinearMap.index : contRepRing 𝕜 H) := by
  rw [contRepRingRes_equivariantIndex]
  exact equivariantIndex_eq_index_of_eq_trivial _ _ _ _
    (DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp)
    (DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp)

end ContIntertwiningMap
