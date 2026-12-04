/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.AlgebraicGeometry.Curves.StableMaps.InfinitesimalAut

/-!
# The automorphism group of `(ℙ¹; 0, ∞)` is infinite

Over a commutative ring `k`, the scalings `[x₀ : x₁] ↦ [a x₀ : x₁]` by units `a ∈ kˣ`, which in
the affine coordinate `t = x₀ / x₁` are `t ↦ a t`, fix the markings `0 = [1 : 0]` and
`∞ = [0 : 1]` of the projective line. They form an injective group homomorphism from `kˣ` to the
automorphism group of the pointed prestable family `(ℙ¹_k; 0, ∞)`. Over an infinite field this
group is therefore infinite: a genus-zero curve with two markings is not stable, and finiteness
of the automorphism group fails with stability.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.Examples.StableMapsProjectiveLine

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [CommRing k]

/-- The scaling `t ↦ a t` by a unit `a`, as an automorphism of `(ℙ¹_k; 0, ∞)`: it fixes both
markings. -/
def zeroInfinityScalingAut (a : kˣ) : Aut (projectiveLineZeroInfinity k) :=
  .of <| PointedPrestableFamily.isoMk (scalingBy k a) (scalingBy_hom_over k a) fun i ↦ by
    rw [projectiveLineZeroInfinity_marking, zeroInfinity_eq]
    exact scalingBy_fixes_polynomialPoint_zero k (RingHom.id k) i a

theorem zeroInfinityScalingAut_asIso_hom_hom (a : kˣ) :
    (zeroInfinityScalingAut k a).asIso.hom.hom = (scalingBy k a).hom :=
  PointedPrestableFamily.isoMk_hom_hom _ _ _

/-- The scalings of `(ℙ¹_k; 0, ∞)` as a group homomorphism from `kˣ`. -/
def zeroInfinityScaling : kˣ →* Aut (projectiveLineZeroInfinity k) where
  toFun := zeroInfinityScalingAut k
  map_one' := Aut.ext (Iso.ext (PointedPrestableFamily.hom_ext
    ((zeroInfinityScalingAut_asIso_hom_hom k 1).trans (by rw [scalingBy_one]; rfl))))
  map_mul' a b := Aut.ext (Iso.ext (PointedPrestableFamily.hom_ext
    ((zeroInfinityScalingAut_asIso_hom_hom k _).trans (by
      rw [Aut.mul_asIso, Iso.trans_hom, PointedPrestableFamily.comp_hom,
        zeroInfinityScalingAut_asIso_hom_hom, zeroInfinityScalingAut_asIso_hom_hom, mul_comm,
        scalingBy_mul, Iso.trans_hom]
      rfl))))

@[simp]
theorem zeroInfinityScaling_asIso_hom_hom (a : kˣ) :
    (zeroInfinityScaling k a).asIso.hom.hom = (scalingBy k a).hom :=
  zeroInfinityScalingAut_asIso_hom_hom k a

/-- Distinct units give distinct automorphisms of `(ℙ¹_k; 0, ∞)`: the scaling by `a` moves the
point `t = 1` to `t = a`. -/
theorem zeroInfinityScaling_injective : Function.Injective (zeroInfinityScaling k) := by
  intro a b h
  have h' : (polynomialPoint k (RingHom.id k) 1 1 ≫ (scalingBy k a).hom :
      Spec (.of k) ⟶ projectiveLine k) = polynomialPoint k (RingHom.id k) 1 1 ≫
        (scalingBy k b).hom := by
    rw [← zeroInfinityScaling_asIso_hom_hom, ← zeroInfinityScaling_asIso_hom_hom, h]
  rw [polynomialPoint_comp_scalingBy, polynomialPoint_comp_scalingBy] at h'
  exact Units.ext (by simpa using polynomialPoint_injective k _ 1 h')

/-- **`(ℙ¹; 0, ∞)` has an infinite automorphism group** over an infinite field, through the
scalings `t ↦ λ t`, `λ ∈ k^×`. -/
example (k : Type u) [Field k] [Infinite k] : Infinite (Aut (projectiveLineZeroInfinity k)) := by
  have := (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
  have : Infinite kˣ :=
    Infinite.of_injective (fun x : ({0}ᶜ : Set k) ↦ Units.mk0 x.val x.property)
      fun x y h ↦ Subtype.ext ((Units.mk0_inj _ _).1 h)
  exact Infinite.of_injective _ (zeroInfinityScaling_injective k)

end TauCeti.Examples.StableMapsProjectiveLine
