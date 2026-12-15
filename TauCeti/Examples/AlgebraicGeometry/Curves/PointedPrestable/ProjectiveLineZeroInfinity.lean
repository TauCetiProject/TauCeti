/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.PointedPrestable
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling

/-!
# The automorphism group of `(ℙ¹; 0, ∞)` is infinite

Over a commutative ring `k`, the projective line `ℙ¹_k` with the two markings `0 = [1 : 0]` and
`∞ = [0 : 1]` is a pointed prestable family over `Spec k`. The names `0` and `∞` refer to the
coordinate `x₁ / x₀` of the chart `D₊(X₀)`, where `[1 : 0]` is the origin.

The scalings `[x₀ : x₁] ↦ [a x₀ : x₁]` by units `a ∈ kˣ`, which in the affine coordinate
`t = x₀ / x₁` are `t ↦ a t`, fix both markings (`t = ∞` and `t = 0` in that coordinate). They
form an injective group homomorphism from `kˣ` to the automorphism group of `(ℙ¹_k; 0, ∞)`.
Over an infinite field this group is therefore infinite: a genus-zero curve with two markings is
not stable, and finiteness of the automorphism group requires stability.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.Examples.PointedProjectiveLine

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [CommRing k]

/-- The markings `0 = [1 : 0]` and `∞ = [0 : 1]` of `ℙ¹_k`. -/
def zeroInfinity : Fin 2 → (Spec (.of k) ⟶ projectiveLine k) :=
  ![polynomialPoint k (RingHom.id k) 0 0, infinitySection k]

/-- Both markings are points with coordinate zero in a polynomial chart. -/
theorem zeroInfinity_eq (i : Fin 2) :
    zeroInfinity k i = polynomialPoint k (RingHom.id k) i 0 := by
  fin_cases i <;> simp [zeroInfinity]

/-- The projective line with the two markings `0` and `∞`. -/
@[simps! -isSimp marking]
def projectiveLineZeroInfinity : PointedPrestableFamily (Spec (.of k)) 2 :=
  PointedPrestableFamily.ofSmooth (projectiveLine k ↘ Spec (.of k)) (zeroInfinity k)
    (fun i ↦ by simp [zeroInfinity_eq, polynomialPoint_over]) fun i j hij ↦ by
      -- `0` lies in the chart `D₊(X₀)`, which misses `∞`.
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      fin_cases i <;> fin_cases j <;> simp only [zeroInfinity] at hy
      · exact absurd rfl hij
      · exact infinitySection_notMem_range_polynomialChartι k y
          (hy ▸ polynomialPoint_mem_range_polynomialChartι k _ 0 _ x)
      · exact infinitySection_notMem_range_polynomialChartι k x
          (hy.symm ▸ polynomialPoint_mem_range_polynomialChartι k _ 0 _ y)
      · exact absurd rfl hij

/-- The scaling `t ↦ a t` by a unit `a`, as an automorphism of `(ℙ¹_k; 0, ∞)`: it fixes both
markings. -/
private def scalingAut (a : kˣ) : Aut (projectiveLineZeroInfinity k) :=
  .of <| PointedPrestableFamily.isoMk (scalingBy k a) (scalingBy_hom_over k a) fun i ↦ by
    rw [projectiveLineZeroInfinity_marking, zeroInfinity_eq]
    exact scalingBy_fixes_polynomialPoint_zero k (RingHom.id k) i a

private theorem scalingAut_asIso_hom_hom (a : kˣ) :
    (scalingAut k a).asIso.hom.hom = (scalingBy k a).hom :=
  PointedPrestableFamily.isoMk_hom_hom _ _ _

/-- The scalings `t ↦ a t` of `(ℙ¹_k; 0, ∞)` by units `a`, as a group homomorphism from `kˣ`. -/
@[no_expose]
def zeroInfinityScaling : kˣ →* Aut (projectiveLineZeroInfinity k) where
  toFun := scalingAut k
  -- The total space of `projectiveLineZeroInfinity k` is `projectiveLine k` only by definition,
  -- so `simp` cannot match lemmas about `scalingBy` against these maps of total spaces: both
  -- identities are `scalingBy_one` and `scalingBy_mul`, read through `scalingAut_asIso_hom_hom`.
  map_one' := Aut.ext (Iso.ext (PointedPrestableFamily.hom_ext
    ((scalingAut_asIso_hom_hom k 1).trans (congrArg Iso.hom (scalingBy_one k)))))
  map_mul' a b := Aut.ext (Iso.ext (PointedPrestableFamily.hom_ext
    ((scalingAut_asIso_hom_hom k _).trans <|
      (congrArg Iso.hom ((congrArg (scalingBy k) (mul_comm a b)).trans (scalingBy_mul k b a))).trans
        (congrArg₂ (· ≫ ·) (scalingAut_asIso_hom_hom k b) (scalingAut_asIso_hom_hom k a)).symm)))

@[simp]
theorem zeroInfinityScaling_asIso_hom_hom (a : kˣ) :
    (zeroInfinityScaling k a).asIso.hom.hom = (scalingBy k a).hom :=
  scalingAut_asIso_hom_hom k a

/-- Distinct units give distinct automorphisms of `(ℙ¹_k; 0, ∞)`. -/
theorem zeroInfinityScaling_injective : Function.Injective (zeroInfinityScaling k) :=
  fun a b h ↦ scalingBy_hom_injective k <| by
    beta_reduce
    rw [← zeroInfinityScaling_asIso_hom_hom, ← zeroInfinityScaling_asIso_hom_hom, h]

/-- **`(ℙ¹; 0, ∞)` has an infinite automorphism group** over an infinite field, through the
scalings `t ↦ λ t`, `λ ∈ k^×`. -/
example (k : Type u) [Field k] [Infinite k] : Infinite (Aut (projectiveLineZeroInfinity k)) := by
  have : Infinite {a : k // a ≠ 0} := (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
  have : Infinite kˣ := Infinite.of_injective _ unitsEquivNeZero.symm.injective
  exact Infinite.of_injective _ (zeroInfinityScaling_injective k)

end TauCeti.Examples.PointedProjectiveLine
