/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Slant
public import TauCeti.AlgebraicTopology.Cohomology.Torus

/-!
# Poincaré classes and their slant coordinates

Let `X` and `T` be spaces, `k` a commutative ring, and let `α j ∈ H¹(X; k)` and `ν j ∈ H¹(T; k)`
be two families of classes of degree one indexed by a finite type. Their **Poincaré class** is

`c(α, ν) = ∑ⱼ pr₁^* αⱼ ⌣ pr₂^* νⱼ ∈ H²(X × T; k)`

(`TopCat.poincareClass`), the image of `∑ⱼ αⱼ ⊗ νⱼ` under the cross product. When `α` is a basis
of `H¹(X; ℤ)` and `T` is the Picard torus `H¹(X; ℝ) / H¹(X; ℤ)` of `X` with the dual coordinate
classes `ν`, this is the Künneth component of type `(1, 1)` of the first Chern class of the
universal flat line bundle over `X × T` (the Poincaré line), which carries the loop classes of the
wall-crossing formula for Seiberg–Witten invariants. Only the class is constructed here, not a
bundle, and the classes `ν` are arbitrary.

Slant products with the homology of `X` turn a class on `X × T` into classes on `T`. For a line
bundle `U` over `X × T` the slant `c₁(U) / γ` by a loop `γ ∈ H₁(X)` is the loop class
`ν(γ) ∈ H¹(T)`, and the slant by the class of a point is the point class `μ ∈ H²(T)`. For the
Poincaré class these are computed by the Kronecker pairing:

* `c(α, ν) / γ = ∑ⱼ ⟨αⱼ, γ⟩ νⱼ` for `γ ∈ H₁(X)` (`TopCat.singularSlant_poincareClass`): the slant
  coordinates of `γ` in the classes `ν` are its periods `⟨αⱼ, γ⟩`;
* the slant by a class of any other degree vanishes
  (`TopCat.singularSlant_poincareClass_of_ne`), in particular the slant by the class of a point
  (`TopCat.singularSlant_singularHomology₀Section_poincareClass`): the Poincaré class contributes no
  point class.

On the two-torus `T² = S¹ × S¹` with its coordinate classes `ν = (pr₁^* θ, pr₂^* θ)`
(`TauCeti.singularCohomologyTorusFst`, `TauCeti.singularCohomologyTorusSnd`), the loop class of `γ`
is the class with coordinates `(⟨α₀, γ⟩, ⟨α₁, γ⟩)`
(`TopCat.singularSlant_poincareClass_torus`), and the cup product of two loop classes is the
determinant of the periods of the two loops,

`ν(γ₀) ⌣ ν(γ₁) = det (⟨αⱼ, γᵢ⟩)ᵢⱼ • (pr₁^* θ ⌣ pr₂^* θ)`

(`TopCat.singularCup_singularSlant_poincareClass_torus`). This is the component of degree two
(the coefficient of the generator `pr₁^* θ ⌣ pr₂^* θ` of `H²(T²; k)`) of the products of loop
classes that enter the wall-crossing formula for Seiberg–Witten invariants with loop insertions
when `b₁(X) = 2`, as for `X = S¹ × Y_φ` with `b₁(Y_φ) = 1` and `α = ([ds], [dt])`
(`TauCeti.MappingTorus.basisAddCircleProd`).

## Main definitions

* `TopCat.poincareClass`: the class `∑ⱼ pr₁^* αⱼ ⌣ pr₂^* νⱼ ∈ H²(X × T; k)`.

## Main results

* `TopCat.singularSlant_poincareClass`: `c(α, ν) / γ = ∑ⱼ ⟨αⱼ, γ⟩ νⱼ`.
* `TopCat.singularSlant_poincareClass_of_ne`: the slant products in degrees other than one vanish.
* `TopCat.singularCup_singularSlant_poincareClass_torus`: on `X × T²`, the cup product of the loop
  classes of `γ₀` and `γ₁` is `det (⟨αⱼ, γᵢ⟩)` times the generator of `H²(T²; k)`.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6 (the slant product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicTopology

universe w

namespace TopCat

variable {k : Type w} [CommRing k] {ι : Type*} [Fintype ι]

section Poincare

variable (X T : TopCat.{w})

/-- **The Poincaré class** of two families `α j ∈ H¹(X; k)` and `ν j ∈ H¹(T; k)` of classes of
degree one: `∑ⱼ pr₁^* αⱼ ⌣ pr₂^* νⱼ ∈ H²(X × T; k)`. For a basis `α` of `H¹(X; ℤ)` and the dual
coordinate classes `ν` of the Picard torus `T` of `X`, it is the Künneth component of type `(1, 1)`
of the first Chern class of the universal flat line bundle (the Poincaré line) over `X × T`. -/
def poincareClass (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    (X ⊗ T).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 2 :=
  ∑ j, (X ⊗ T).singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl
    (TopCat.singularCohomologyMap (fst X T) 1 (α j))
    (TopCat.singularCohomologyMap (snd X T) 1 (ν j))

variable {X T}

/-- The Poincaré class is the sum of the cup products `pr₁^* αⱼ ⌣ pr₂^* νⱼ`. -/
lemma poincareClass_def
    (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) :
    poincareClass X T α ν = ∑ j, (X ⊗ T).singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl
      (TopCat.singularCohomologyMap (fst X T) 1 (α j))
      (TopCat.singularCohomologyMap (snd X T) 1 (ν j)) :=
  (rfl)

/-- **The slant coordinates of a loop**: the slant product of the Poincaré class `c(α, ν)` by a
class `γ ∈ H₁(X; k)` is `∑ⱼ ⟨αⱼ, γ⟩ νⱼ`. For the first Chern class of a line bundle over `X × T`
this slant is the loop class `ν(γ) ∈ H¹(T; k)`. -/
@[simp]
theorem singularSlant_poincareClass
    (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (γ : ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj (𝟙_ (ModuleCat.{w} k))).obj X) :
    singularSlant k (𝟙_ (ModuleCat.{w} k)) X T (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2 rfl γ
        (poincareClass X T α ν) =
      ∑ j, (X.singularKronecker k 1 (α j) γ : k) • ν j := by
  simp only [poincareClass_def, map_sum, singularSlant_singularCup_singularCohomologyMap_fst_snd,
    singularSlant_singularCross_leftUnitor]

/-- The slant product of the Poincaré class `c(α, ν) ∈ H²(X × T; k)` by a homology class of `X` of
degree other than one vanishes. -/
theorem singularSlant_poincareClass_of_ne
    (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    {p q : ℕ} (h : p + q = 2) (hp : p ≠ 1)
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ (ModuleCat.{w} k))).obj X) :
    singularSlant k (𝟙_ (ModuleCat.{w} k)) X T (λ_ (𝟙_ (ModuleCat.{w} k))).hom p q 2 h x
        (poincareClass X T α ν) = 0 := by
  simp only [poincareClass_def, map_sum, singularSlant_singularCup_singularCohomologyMap_fst_snd,
    singularSlant_singularCross_of_ne _ _ _ _ _ _ hp, Finset.sum_const_zero]

/-- **The Poincaré class has no point class**: its slant product by the class `[x] ∈ H₀(X; k)` of a
point vanishes. -/
@[simp]
theorem singularSlant_singularHomology₀Section_poincareClass
    (α : ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (ν : ι → T.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1) (x : X)
    (r : k) :
    singularSlant k (𝟙_ (ModuleCat.{w} k)) X T (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 2 2 (zero_add 2)
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x r) (poincareClass X T α ν) =
      0 :=
  singularSlant_poincareClass_of_ne α ν (zero_add 2) zero_ne_one _

end Poincare

section Torus

variable {X : TopCat.{w}}

/-- **The loop classes of the Poincaré class on `X × T²`**: for two classes `α₀, α₁ ∈ H¹(X; k)` and
the coordinate classes `(pr₁^* θ, pr₂^* θ)` of the torus `T² = S¹ × S¹`, the slant product of
their Poincaré class by `γ ∈ H₁(X; k)` is the class with coordinates `(⟨α₀, γ⟩, ⟨α₁, γ⟩)`. -/
theorem singularSlant_poincareClass_torus
    (α : Fin 2 → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (γ : ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj (𝟙_ (ModuleCat.{w} k))).obj X) :
    singularSlant k (𝟙_ (ModuleCat.{w} k)) X (sphere.{w} 1 ⊗ sphere.{w} 1)
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2 rfl γ
        (poincareClass X _ α
          ![TauCeti.singularCohomologyTorusFst k, TauCeti.singularCohomologyTorusSnd k]) =
      TauCeti.singularCohomologyTorusOneEquiv k
        ((X.singularKronecker k 1 (α 0) γ : k), (X.singularKronecker k 1 (α 1) γ : k)) := by
  rw [singularSlant_poincareClass, Fin.sum_univ_two, TauCeti.singularCohomologyTorusOneEquiv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- **The product of two loop classes is the determinant of their periods.** For two classes
`α₀, α₁ ∈ H¹(X; k)` and the coordinate classes `(pr₁^* θ, pr₂^* θ)` of the torus `T² = S¹ × S¹`,
the cup product of the slant products of their Poincaré class by two classes `γ₀, γ₁ ∈ H₁(X; k)` is
`det (⟨αⱼ, γᵢ⟩)ᵢⱼ` times the generator `pr₁^* θ ⌣ pr₂^* θ` of `H²(T²; k)`
(`TauCeti.singularCohomologyTorusTwoEquiv`). -/
theorem singularCup_singularSlant_poincareClass_torus
    (α : Fin 2 → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1)
    (γ : Fin 2 → ((singularHomologyFunctor (ModuleCat.{w} k) 1).obj
      (𝟙_ (ModuleCat.{w} k))).obj X) :
    (sphere.{w} 1 ⊗ sphere.{w} 1).singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl
        (singularSlant k (𝟙_ (ModuleCat.{w} k)) X (sphere.{w} 1 ⊗ sphere.{w} 1)
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2 rfl (γ 0)
          (poincareClass X _ α
            ![TauCeti.singularCohomologyTorusFst k, TauCeti.singularCohomologyTorusSnd k]))
        (singularSlant k (𝟙_ (ModuleCat.{w} k)) X (sphere.{w} 1 ⊗ sphere.{w} 1)
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom 1 1 2 rfl (γ 1)
          (poincareClass X _ α
            ![TauCeti.singularCohomologyTorusFst k, TauCeti.singularCohomologyTorusSnd k])) =
      TauCeti.singularCohomologyTorusTwoEquiv k
        (Matrix.of fun i j ↦ (X.singularKronecker k 1 (α j) (γ i) : k)).det := by
  rw [singularSlant_poincareClass_torus, singularSlant_poincareClass_torus,
    TauCeti.singularCup_singularCohomologyTorusOneEquiv, Matrix.det_fin_two]
  simp only [Matrix.of_apply]

end Torus

end TopCat
