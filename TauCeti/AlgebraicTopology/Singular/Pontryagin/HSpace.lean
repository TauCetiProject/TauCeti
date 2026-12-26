/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.Basic
public import TauCeti.Topology.Homotopy.HSpace
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.RingTheory.Regular.Category
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The Pontryagin product on the homology of an H-space

Let `X` be an H-space, `k` a commutative ring and `A` a `k`-algebra. The **Pontryagin product**
`Hₚ(X; A) → H_q(X; A) → Hₙ(X; A)`, for `p + q = n`, is the homology cross product followed by the
maps induced by the multiplication `A ⊗ A → A` and by the multiplication `X × X → X`
(`TauCeti.HSpace.pontryaginMul`), a case of `TopCat.singularHomologyCrossPairing`. An
H-space need not be associative, so neither need this product be.
On a topological monoid, with coefficients in `k`, it is the Pontryagin product
`TopCat.pontryaginMul` (`TauCeti.HSpace.pontryaginMul_toHSpace`).

All homology groups are taken in `k`-modules. Hence the products with coefficients in `k` and in a
quotient ring `k/r` live in the same category, and the Bockstein homomorphism
`Hₙ₊₁(X; k/r) → Hₙ(X; k)` can be applied to the latter.

## Main results

* `TauCeti.HSpace.singularHomologyFunctor_map_pontryaginMul`: an H-map `f` satisfies
  `f_* (a · b) = f_* a · f_* b`.
* `TauCeti.HSpace.singularHomologyFunctor_map_app_pontryaginMul`: so does the map
  induced by a homomorphism of coefficient algebras.
* `TauCeti.HSpace.singularHomologyBocksteinOfRegular_pontryaginMul_eq_zero`: the Bockstein
  homomorphism of a regular element `r` vanishes on the product of two classes of `H_*(X; k/r)` on
  which it vanishes, because these are reductions of classes with coefficients in `k`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C (the Pontryagin
  product) and Section 3.E (Bockstein homomorphisms).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TensorProduct MonObj

universe w

namespace TauCeti.HSpace

/-- The multiplication of an H-space as a morphism `X ⊗ X ⟶ X` for the cartesian monoidal structure
of `TopCat`. -/
def hmulHom (X : Type w) [TopologicalSpace X] [HSpace X] :
    TopCat.of X ⊗ TopCat.of X ⟶ TopCat.of X :=
  TopCat.ofHom HSpace.hmul

@[simp]
lemma hmulHom_apply {X : Type w} [TopologicalSpace X] [HSpace X] (x : X × X) :
    hmulHom X x = HSpace.hmul x :=
  (rfl)

/-- The two maps `X × X → Y` that an H-map `f : X → Y` relates by a homotopy, written as composites
with the multiplications `TauCeti.HSpace.hmulHom`. -/
theorem homotopic_hmulHom {X Y : Type w} [TopologicalSpace X] [HSpace X] [TopologicalSpace Y]
    [HSpace Y] {f : C(X, Y)} (hf : f.IsHMap) :
    (hmulHom X ≫ TopCat.ofHom f).hom.Homotopic
      ((TopCat.ofHom f ⊗ₘ TopCat.ofHom f) ≫ hmulHom Y).hom := by
  have hX : (hmulHom X ≫ TopCat.ofHom f).hom = f.comp HSpace.hmul :=
    ContinuousMap.ext fun x ↦ congrArg f (hmulHom_apply x)
  have hY : ((TopCat.ofHom f ⊗ₘ TopCat.ofHom f) ≫ hmulHom Y).hom =
      HSpace.hmul.comp (f.prodMap f) :=
    ContinuousMap.ext fun x ↦ (congrArg (hmulHom Y) (TopCat.tensor_apply _ _ x)).trans
      (hmulHom_apply (f x.1, f x.2))
  rw [hX, hY]
  exact ContinuousMap.isHMap_iff.1 hf

variable (k : Type w) [CommRing k] (A : Type w) [Ring A] [Algebra k A]
  (X : Type w) [TopologicalSpace X] [HSpace X]

/-- **The Pontryagin product** `Hₚ(X; A) → H_q(X; A) → Hₙ(X; A)`, for `p + q = n`, on the singular
homology of an H-space `X` with coefficients in a `k`-algebra `A`: the homology cross product
followed by the maps induced by the multiplications of `A` and of `X`. -/
def pontryaginMul (p q n : ℕ) (h : p + q = n) :
    singularHomologyModule k A X p →ₗ[k] singularHomologyModule k A X q →ₗ[k]
    singularHomologyModule k A X n :=
  TensorProduct.curry (TopCat.singularHomologyCrossPairing (hmulHom X)
    (ModuleCat.ofHom (LinearMap.mul' k A)) p q n h).hom

variable {k A X}

/-- The Pontryagin product of `a` and `b` is the product `TopCat.singularHomologyCrossPairing` of
the multiplications of the H-space and of the coefficients, evaluated at `a ⊗ b`. -/
lemma pontryaginMul_apply (p q n : ℕ) (h : p + q = n) (a : singularHomologyModule k A X p)
    (b : singularHomologyModule k A X q) :
    pontryaginMul k A X p q n h a b =
      TopCat.singularHomologyCrossPairing (hmulHom X) (ModuleCat.ofHom (LinearMap.mul' k A)) p q n h
        (a ⊗ₜ[k] b) :=
  (rfl)

/-- With coefficients in `k` itself, the Pontryagin product is the image of the bilinear cross
product under the multiplication `X × X → X`. -/
theorem pontryaginMul_eq_map_singularHomologyCrossBilinear (p q n : ℕ) (h : p + q = n)
    (a : singularHomologyModule k k X p) (b : singularHomologyModule k k X q) :
    pontryaginMul k k X p q n h a b =
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map (hmulHom X)
        (TopCat.singularHomologyCrossBilinear k (TopCat.of X) (TopCat.of X) p q n h a b) := by
  rw [pontryaginMul_apply, ModuleCat.ofHom_mul'_eq_leftUnitor_hom,
    TopCat.singularHomologyCrossPairing_def]
  -- `singularHomologyCrossBilinear` is stated for the homology of `singularChains k` and for
  -- `TopCat.of (X × X)`, which are by definition the values of `singularHomologyFunctor` with
  -- coefficients `k` and the product `TopCat.of X ⊗ TopCat.of X`
  exact congrArg _ (TopCat.singularHomologyCrossBilinear_apply k _ _ p q n h a b).symm

section Naturality

variable {Y : Type w} [TopologicalSpace Y] [HSpace Y]

/-- **Naturality of the Pontryagin product** in the H-space: an H-map `f` satisfies
`f_* (a · b) = f_* a · f_* b`. -/
theorem singularHomologyFunctor_map_pontryaginMul {f : C(X, Y)} (hf : f.IsHMap) (p q n : ℕ)
    (h : p + q = n) (a : singularHomologyModule k A X p) (b : singularHomologyModule k A X q) :
    ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k A)).map (TopCat.ofHom f)
        (pontryaginMul k A X p q n h a b) =
      pontryaginMul k A Y p q n h
        (((singularHomologyFunctor (ModuleCat.{w} k) p).obj (ModuleCat.of k A)).map
          (TopCat.ofHom f) a)
        (((singularHomologyFunctor (ModuleCat.{w} k) q).obj (ModuleCat.of k A)).map
          (TopCat.ofHom f) b) := by
  have hf' : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k A)).map
      (hmulHom X ≫ TopCat.ofHom f) =
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k A)).map
          ((TopCat.ofHom f ⊗ₘ TopCat.ofHom f) ≫ hmulHom Y) :=
    ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic _ n (homotopic_hmulHom hf)
  have key := TopCat.map_tensorHom_map_singularHomologyCrossPairing (hmulHom Y)
    (R := ModuleCat.of k A) (S := ModuleCat.of k A) (T := ModuleCat.of k A)
    (ModuleCat.ofHom (LinearMap.mul' k A)) p q n h (TopCat.ofHom f) (TopCat.ofHom f)
  rw [TopCat.singularHomologyCrossPairing_def ((TopCat.ofHom f ⊗ₘ TopCat.ofHom f) ≫ hmulHom Y),
    ← hf', ← TopCat.singularHomologyCrossPairing_def,
    ← TopCat.singularHomologyCrossPairing_comp_map] at key
  rw [pontryaginMul_apply, pontryaginMul_apply, ← ModuleCat.MonoidalCategory.tensorHom_tmul,
    ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, key]

end Naturality

/-- **Naturality of the Pontryagin product** in the coefficients: the map `φ_*` induced by a
homomorphism `φ : A → B` of `k`-algebras satisfies `φ_* (a · b) = φ_* a · φ_* b`. -/
theorem singularHomologyFunctor_map_app_pontryaginMul {B : Type w} [Ring B] [Algebra k B]
    (φ : A →ₐ[k] B) (p q n : ℕ) (h : p + q = n) (a : singularHomologyModule k A X p)
    (b : singularHomologyModule k A X q) :
    ((singularHomologyFunctor (ModuleCat.{w} k) n).map (ModuleCat.ofHom φ.toLinearMap)).app
        (TopCat.of X) (pontryaginMul k A X p q n h a b) =
      pontryaginMul k B X p q n h
        (((singularHomologyFunctor (ModuleCat.{w} k) p).map
          (ModuleCat.ofHom φ.toLinearMap)).app (TopCat.of X) a)
        (((singularHomologyFunctor (ModuleCat.{w} k) q).map
          (ModuleCat.ofHom φ.toLinearMap)).app (TopCat.of X) b) := by
  have hφ : (ModuleCat.ofHom φ.toLinearMap ⊗ₘ ModuleCat.ofHom φ.toLinearMap) ≫
        ModuleCat.ofHom (LinearMap.mul' k B) =
      ModuleCat.ofHom (LinearMap.mul' k A) ≫ ModuleCat.ofHom φ.toLinearMap := by
    ext : 1
    exact TensorProduct.ext' fun x y ↦ (map_mul φ x y).symm
  have key := TopCat.map_app_tensorHom_map_app_singularHomologyCrossPairing (hmulHom X)
    (ModuleCat.ofHom (LinearMap.mul' k B)) p q n h (ModuleCat.ofHom φ.toLinearMap)
    (ModuleCat.ofHom φ.toLinearMap)
  rw [hφ, ← TopCat.singularHomologyCrossPairing_comp_map_app] at key
  rw [pontryaginMul_apply, pontryaginMul_apply, ← ModuleCat.MonoidalCategory.tensorHom_tmul,
    ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, key]

/-- On a topological monoid `M`, with the H-space structure given by its multiplication, the
Pontryagin product with coefficients in `k` is the product `TopCat.pontryaginMul` of the monoid
object `TopCat.of M`. -/
theorem pontryaginMul_toHSpace {M : Type w} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    (p q n : ℕ) (h : p + q = n) :
    letI := IsTopologicalGroup.toHSpace M
    pontryaginMul k k M p q n h = TopCat.pontryaginMul k (TopCat.of M) p q n h := by
  let := IsTopologicalGroup.toHSpace M
  have hM : hmulHom M = μ[TopCat.of M] := by
    ext x
    -- Mathlib defines the multiplication of this H-space as `(x, y) ↦ x * y`
    exact (hmulHom_apply x).trans (TopCat.of_mul_apply x).symm
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  rw [pontryaginMul_apply, ModuleCat.ofHom_mul'_eq_leftUnitor_hom, hM, TopCat.pontryaginMul_apply,
    TopCat.pontryaginProduct_eq_singularHomologyCrossPairing, MonObj.mul_def]

section Bockstein

open scoped Pointwise

variable {r : k} (hr : IsSMulRegular k r)

/-- The reduction `H_*(X; k) → H_*(X; k/r)` respects the Pontryagin products. -/
theorem singularHomologyReduction_pontryaginMul (p q n : ℕ) (h : p + q = n)
    (a : singularHomologyModule k k X p) (b : singularHomologyModule k k X q) :
    (TopCat.of X).singularHomologyReduction (ModuleCat.of k k) r n
        (pontryaginMul k k X p q n h a b) =
      pontryaginMul k (QuotSMulTop r k) X p q n h
        ((TopCat.of X).singularHomologyReduction (ModuleCat.of k k) r p a)
        ((TopCat.of X).singularHomologyReduction (ModuleCat.of k k) r q b) := by
  -- `QuotSMulTop r k` is the quotient ring of `k` by the ideal `r • ⊤`
  rw [TopCat.singularHomologyReduction, TopCat.singularHomologyReduction,
    TopCat.singularHomologyReduction, ModuleCat.smulShortComplex_self_g]
  exact singularHomologyFunctor_map_app_pontryaginMul (Ideal.Quotient.mkₐ k (r • (⊤ : Ideal k)))
    p q n h a b

/-- **The Bockstein homomorphism vanishes on products of classes on which it vanishes.** Let `r` be
an element of `k` that is not a zero divisor, and let `β : Hₙ₊₁(X; k/r) → Hₙ(X; k)` be its
Bockstein homomorphism. If `β a = 0` and `β b = 0`, then `β (a · b) = 0`: the classes `a` and `b`
are reductions of classes with coefficients in `k`, so their product is one too. -/
theorem singularHomologyBocksteinOfRegular_pontryaginMul_eq_zero {p q n p' q' n' : ℕ}
    (h : p + q = n) (hp : p' + 1 = p) (hq : q' + 1 = q) (hn : n' + 1 = n)
    {a : singularHomologyModule k (QuotSMulTop r k) X p}
    {b : singularHomologyModule k (QuotSMulTop r k) X q}
    (ha : (TopCat.of X).singularHomologyBocksteinOfRegular (M := ModuleCat.of k k) hr p p' hp a = 0)
    (hb : (TopCat.of X).singularHomologyBocksteinOfRegular (M := ModuleCat.of k k) hr q q' hq b =
      0) :
    (TopCat.of X).singularHomologyBocksteinOfRegular (M := ModuleCat.of k k) hr n n' hn
      (pontryaginMul k (QuotSMulTop r k) X p q n h a b) = 0 := by
  obtain ⟨a, rfl⟩ := (TopCat.singularHomologyBocksteinOfRegular_eq_zero_iff hr _ _ _ hp _).1 ha
  obtain ⟨b, rfl⟩ := (TopCat.singularHomologyBocksteinOfRegular_eq_zero_iff hr _ _ _ hq _).1 hb
  exact (TopCat.singularHomologyBocksteinOfRegular_eq_zero_iff hr _ _ _ hn _).2
    ⟨_, singularHomologyReduction_pontryaginMul p q n h a b⟩

end Bockstein

end TauCeti.HSpace
