/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.Basic
public import TauCeti.Topology.Homotopy.HSpace
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The Pontryagin product on the homology of an H-space

Let `X` be an H-space, `k` a commutative ring and `A` a `k`-algebra. The **Pontryagin product**
`Hₚ(X; A) → H_q(X; A) → Hₙ(X; A)`, for `p + q = n`, is the homology cross product followed by the
maps induced by the multiplication `A ⊗ A → A` and by the multiplication `X × X → X`
(`HSpace.pontryaginMul`). An H-space need not be associative, so neither need this product be.
On a topological monoid it is the Pontryagin product `TopCat.pontryaginMul`
(`HSpace.pontryaginMul_toHSpace`).

All homology groups are taken in `k`-modules. Hence the products with coefficients in `k` and in a
quotient ring `k/r` live in the same category, and the Bockstein homomorphism
`Hₙ₊₁(X; k/r) → Hₙ(X; k)` can be applied to the latter.

## Main results

* `HSpace.map_pontryaginMul`: an H-map `f` satisfies `f_* (a · b) = f_* a · f_* b`.
* `HSpace.map_coefficient_pontryaginMul`: so does the map induced by a homomorphism of coefficient
  algebras.
* `HSpace.singularHomologyBocksteinOfRegular_pontryaginMul_eq_zero`: the Bockstein homomorphism of a
  regular element `r` vanishes on the product of two classes of `H_*(X; k/r)` on which it vanishes,
  because these are reductions of classes with coefficients in `k`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C (the Pontryagin
  product) and Section 3.E (Bockstein homomorphisms).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TensorProduct MonObj

universe w

namespace HSpace

/-- The singular homology `Hₙ(X; A)` of a space `X` with coefficients in a `k`-module `A`, as a
`k`-module. -/
abbrev Homology (k : Type w) [CommRing k] (A : Type w) [AddCommGroup A] [Module k A] (X : Type w)
    [TopologicalSpace X] (n : ℕ) : ModuleCat.{w} k :=
  ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k A)).obj (TopCat.of X)

/-- The multiplication of an H-space as a morphism `X ⊗ X ⟶ X` for the cartesian monoidal structure
of `TopCat`. -/
def hmulHom (X : Type w) [TopologicalSpace X] [HSpace X] :
    TopCat.of X ⊗ TopCat.of X ⟶ TopCat.of X :=
  TopCat.ofHom HSpace.hmul

@[simp]
lemma hmulHom_apply {X : Type w} [TopologicalSpace X] [HSpace X] (x : X × X) :
    hmulHom X x = HSpace.hmul x :=
  (rfl)

/-- An H-map induces on homology a map compatible with those induced by the multiplications. -/
lemma map_tensorHom_comp_map_hmulHom {C : Type*} [Category* C] [Limits.HasCoproducts.{w} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (n : ℕ) {X Y : Type w} [TopologicalSpace X]
    [HSpace X] [TopologicalSpace Y] [HSpace Y] {f : C(X, Y)} (hf : f.IsHMap) :
    ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom f ⊗ₘ TopCat.ofHom f) ≫
        ((singularHomologyFunctor C n).obj R).map (hmulHom Y) =
      ((singularHomologyFunctor C n).obj R).map (hmulHom X) ≫
        ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom f) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  -- in `TopCat` the tensor product of maps is their product, so both sides are the maps induced by
  -- the two homotopic maps in the definition of an H-map
  exact (ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic R n
    (ContinuousMap.isHMap_iff.1 hf)).symm

variable (k : Type w) [CommRing k] (A : Type w) [Ring A] [Algebra k A]
  (X : Type w) [TopologicalSpace X] [HSpace X]

/-- **The Pontryagin product** `Hₚ(X; A) → H_q(X; A) → Hₙ(X; A)`, for `p + q = n`, on the singular
homology of an H-space `X` with coefficients in a `k`-algebra `A`: the homology cross product
followed by the maps induced by the multiplications of `A` and of `X`. -/
def pontryaginMul (p q n : ℕ) (h : p + q = n) :
    Homology k A X p →ₗ[k] Homology k A X q →ₗ[k]
    Homology k A X n :=
  TensorProduct.curry
    (TopCat.singularHomologyCross (TopCat.of X) (TopCat.of X) (ModuleCat.of k A)
        (ModuleCat.of k A) p q n h ≫
      ((singularHomologyFunctor (ModuleCat.{w} k) n).map
        (ModuleCat.ofHom (LinearMap.mul' k A))).app (TopCat.of X ⊗ TopCat.of X) ≫
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k A)).map
        (hmulHom X)).hom

variable {k A X}

/-- The Pontryagin product of `a` and `b` is the image of their cross product under the
multiplications of the coefficients and of the H-space. -/
lemma pontryaginMul_apply (p q n : ℕ) (h : p + q = n) (a : Homology k A X p)
    (b : Homology k A X q) :
    pontryaginMul k A X p q n h a b =
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k A)).map
        (hmulHom X)
        (((singularHomologyFunctor (ModuleCat.{w} k) n).map
          (ModuleCat.ofHom (LinearMap.mul' k A))).app (TopCat.of X ⊗ TopCat.of X)
          (TopCat.singularHomologyCross (TopCat.of X) (TopCat.of X) (ModuleCat.of k A)
            (ModuleCat.of k A) p q n h (a ⊗ₜ[k] b))) :=
  (rfl)

/-- The multiplication of `k` is the left unitor of the monoidal unit `k` of `k`-modules. -/
private lemma ofHom_mul'_self :
    ModuleCat.ofHom (LinearMap.mul' k k) = (λ_ (𝟙_ (ModuleCat.{w} k))).hom := by
  ext
  exact (one_mul (1 : k)).trans (one_smul k (1 : k)).symm

/-- With coefficients in `k` itself, the Pontryagin product is the image of the bilinear cross
product under the multiplication `X × X → X`. -/
theorem pontryaginMul_self_eq (p q n : ℕ) (h : p + q = n) (a : Homology k k X p)
    (b : Homology k k X q) :
    pontryaginMul k k X p q n h a b =
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map (hmulHom X)
        (TopCat.singularHomologyCrossBilinear k (TopCat.of X) (TopCat.of X) p q n h a b) := by
  rw [pontryaginMul_apply, ofHom_mul'_self]
  -- the two sides present `X × X` and the homology of `singularChains k` differently, up to
  -- definitional equality
  exact congrArg _ (TopCat.singularHomologyCrossBilinear_apply k _ _ p q n h a b).symm

section Naturality

variable {Y : Type w} [TopologicalSpace Y] [HSpace Y]

/-- **Naturality of the Pontryagin product** in the H-space: an H-map `f` satisfies
`f_* (a · b) = f_* a · f_* b`. -/
theorem map_pontryaginMul {f : C(X, Y)} (hf : f.IsHMap) (p q n : ℕ) (h : p + q = n)
    (a : Homology k A X p) (b : Homology k A X q) :
    ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k A)).map (TopCat.ofHom f)
        (pontryaginMul k A X p q n h a b) =
      pontryaginMul k A Y p q n h
        (((singularHomologyFunctor (ModuleCat.{w} k) p).obj (ModuleCat.of k A)).map
          (TopCat.ofHom f) a)
        (((singularHomologyFunctor (ModuleCat.{w} k) q).obj (ModuleCat.of k A)).map
          (TopCat.ofHom f) b) := by
  have key := TopCat.singularHomologyCross_naturality_assoc (TopCat.ofHom f) (TopCat.ofHom f)
    (ModuleCat.of k A) (ModuleCat.of k A) p q n h
    (((singularHomologyFunctor (ModuleCat.{w} k) n).map
      (ModuleCat.ofHom (LinearMap.mul' k A))).app (TopCat.of Y ⊗ TopCat.of Y) ≫
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k A)).map
          (hmulHom Y))
  rw [NatTrans.naturality_assoc, map_tensorHom_comp_map_hmulHom _ n hf] at key
  exact (congrArg (fun g ↦ g (a ⊗ₜ b)) key).symm

end Naturality

/-- **Naturality of the Pontryagin product** in the coefficients: the map `φ_*` induced by a
homomorphism `φ : A → B` of `k`-algebras satisfies `φ_* (a · b) = φ_* a · φ_* b`. -/
theorem map_coefficient_pontryaginMul {B : Type w} [Ring B] [Algebra k B] (φ : A →ₐ[k] B)
    (p q n : ℕ) (h : p + q = n) (a : Homology k A X p) (b : Homology k A X q) :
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
  have key := TopCat.singularHomologyCross_coefficient_naturality_assoc (TopCat.of X)
    (TopCat.of X) (ModuleCat.ofHom φ.toLinearMap) (ModuleCat.ofHom φ.toLinearMap) p q n h
    (((singularHomologyFunctor (ModuleCat.{w} k) n).map
      (ModuleCat.ofHom (LinearMap.mul' k B))).app (TopCat.of X ⊗ TopCat.of X) ≫
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k B)).map
          (hmulHom X))
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hφ, Functor.map_comp,
    NatTrans.comp_app_assoc, ← ((singularHomologyFunctor (ModuleCat.{w} k) n).map
      (ModuleCat.ofHom φ.toLinearMap)).naturality] at key
  exact (congrArg (fun g ↦ g (a ⊗ₜ b)) key).symm

/-- On a topological monoid `M`, with the H-space structure given by its multiplication, the
Pontryagin product is the product `TopCat.pontryaginMul` of the monoid object `TopCat.of M`. -/
theorem pontryaginMul_toHSpace {M : Type w} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    (p q n : ℕ) (h : p + q = n) :
    letI := IsTopologicalGroup.toHSpace M
    pontryaginMul k k M p q n h = TopCat.pontryaginMul k (TopCat.of M) p q n h := by
  let := IsTopologicalGroup.toHSpace M
  have hM : hmulHom M = μ[TopCat.of M] := rfl
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  rw [pontryaginMul_apply, ofHom_mul'_self, hM]
  exact ((TopCat.pontryaginMul_apply p q n h a b).trans
    (ConcreteCategory.congr_hom (TopCat.pontryaginProduct_def (TopCat.of M)
      (𝟙_ (ModuleCat.{w} k)) p q n h) (a ⊗ₜ b))).symm

section Bockstein

open scoped Pointwise

variable {r : k} (hr : IsSMulRegular k r)

/-- The reduction `H_*(X; k) → H_*(X; k/r)` respects the Pontryagin products. -/
theorem reduction_pontryaginMul (p q n : ℕ) (h : p + q = n) (a : Homology k k X p)
    (b : Homology k k X q) :
    (TopCat.of X).singularHomologyReduction (ModuleCat.of k k) r n
        (pontryaginMul k k X p q n h a b) =
      pontryaginMul k (QuotSMulTop r k) X p q n h
        ((TopCat.of X).singularHomologyReduction (ModuleCat.of k k) r p a)
        ((TopCat.of X).singularHomologyReduction (ModuleCat.of k k) r q b) :=
  -- `QuotSMulTop r k` is the quotient ring of `k` by the ideal `r • ⊤`, and the second map of
  -- `ModuleCat.smulShortComplex` is its quotient map
  map_coefficient_pontryaginMul (Ideal.Quotient.mkₐ k (r • (⊤ : Ideal k))) p q n h a b

/-- **The Bockstein homomorphism vanishes on products of classes on which it vanishes.** Let `r` be
an element of `k` that is not a zero divisor, and let `β : Hₙ₊₁(X; k/r) → Hₙ(X; k)` be its
Bockstein homomorphism. If `β a = 0` and `β b = 0`, then `β (a · b) = 0`: the classes `a` and `b`
are reductions of classes with coefficients in `k`, so their product is one too. -/
theorem singularHomologyBocksteinOfRegular_pontryaginMul_eq_zero {p q n p' q' n' : ℕ}
    (h : p + q = n) (hp : p' + 1 = p) (hq : q' + 1 = q) (hn : n' + 1 = n)
    {a : Homology k (QuotSMulTop r k) X p} {b : Homology k (QuotSMulTop r k) X q}
    (ha : (TopCat.of X).singularHomologyBocksteinOfRegular (M := ModuleCat.of k k) hr p p' hp a = 0)
    (hb : (TopCat.of X).singularHomologyBocksteinOfRegular (M := ModuleCat.of k k) hr q q' hq b =
      0) :
    (TopCat.of X).singularHomologyBocksteinOfRegular (M := ModuleCat.of k k) hr n n' hn
      (pontryaginMul k (QuotSMulTop r k) X p q n h a b) = 0 := by
  obtain ⟨a, rfl⟩ := (TopCat.singularHomologyBocksteinOfRegular_eq_zero_iff hr _ _ _ hp _).1 ha
  obtain ⟨b, rfl⟩ := (TopCat.singularHomologyBocksteinOfRegular_eq_zero_iff hr _ _ _ hq _).1 hb
  exact (TopCat.singularHomologyBocksteinOfRegular_eq_zero_iff hr _ _ _ hn _).2
    ⟨_, reduction_pontryaginMul p q n h a b⟩

end Bockstein

end HSpace
