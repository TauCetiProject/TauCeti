/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.CrossProduct
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.One

/-!
# The bilinear cross product with coefficients in a commutative ring

The singular homology cross product lands in homology with coefficients in `k ⊗ k`.
Identifying these coefficients with `k` by multiplication gives a bilinear map on the
homology of the singular chain complexes with coefficients in `k`. This form of the API
lets one use linearity to track multiplicities of parametrized products of cycles.

The construction uses `TopCat.singularHomologyCross` and its naturality, without choosing
cycle representatives. Its graded commutativity
(`TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding`) reads: the swap
`A × B → B × A` sends `a × b` to `(-1)^(p q) b × a`
(`TopCat.singularHomologyMap_prodSwap_singularHomologyCrossBilinear`). It is associative,
`(a × b) × c = a × (b × c)` under `(A × B) × C ≃ A × (B × C)`
(`TopCat.singularHomologyMap_prodAssoc_singularHomologyCrossBilinear`).

The projections of `X × Y` kill cross products with a class of positive degree in the other
factor: `pr₂_* (a × b) = 0` when `a` has positive degree
(`TopCat.singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero`), and
`pr₁_* (a × b) = 0` when `b` has positive degree
(`TopCat.singularHomologyMap_fst_singularHomologyCrossBilinear_eq_zero`). The projection factors
through the product with a point, whose homology vanishes in positive degrees. For instance,
every class of `H₂(S¹ × Y; k)` in the image of `[S¹] × H₁(Y; k)` maps to zero in `H₂(Y; k)`, so
every class pulled back from `Y` along the projection vanishes on it.

On cycles the cross product is computed by the shuffle product of chains
`TopCat.singularChainsCross`, a bilinear map: `[z] × [z']` is the class of any cycle lying over the
shuffle product of the chains of `z` and `z'` (`TopCat.singularHomologyCrossBilinear_homologyπ`).
This bilinear map is the simplicial cross product `TauCeti.singularCrossProduct` (the shuffle map
`TopCat.shuffle` with the coefficients `k ⊗ k` identified with `k`) in one bidegree
(`TopCat.singularChainsCross_apply`).
On a pair of singular simplices it is the shuffle chain of `Δ[p] × Δ[q]` pushed forward along the
map classifying the pair (`TopCat.singularChainsCross_simplexChain`). With a `1`-simplex `y`, the
shuffle product of a `p`-simplex `x` is the signed sum `∑ᵣ (-1)^(p + r) (sᵣ x, αᵣ^* y)` over the
`p + 1` simplices of the prism `Δ[p] × Δ[1]` (`TopCat.singularChainsCross_simplexChain_one`).

In bidegree `(1, 1)` this is explicit. For singular `1`-simplices `x` of `A` and `y` of `B`, the
shuffle product `(s₁ x, s₀ y) - (s₀ x, s₁ y)` (`TopCat.shuffleChainOneOne`) is a cycle when the
chains of `x` and `y` are (`TopCat.singularChains_d_shuffleChainOneOne`), and the cross product of
the classes of `x` and `y` is its class
(`TopCat.singularHomologyCrossBilinear_homologyπ_one_one`). This is the explicit cycle on which
integrals over a product of two loops are computed.

For arbitrary module coefficients `R` and `S`, the cross product
`Hᵢ(X; R) ⊗ Hⱼ(Y; S) ⟶ Hₙ(X × Y; R ⊗ S)` is natural for maps of both factors on pure tensors,
`(f × g)_*(α × β) = f_* α × g_* β` (`TauCeti.homologyMap_prodMap_singularHomologyCross_tmul`),
and additive in the second factor (`TauCeti.singularHomologyCross_tmul_sub`).

The cross product `a × r[y]` with the class of a point `y` weighted by `r` is `r` times the image of
`a` under the inclusion `x ↦ (x, y)`
(`TopCat.singularHomologyCrossBilinear_singularHomology₀Section`), and symmetrically for `r[x] × b`
(`TopCat.singularHomologyCrossBilinear_singularHomology₀Section_left`).

## References

* A. Hatcher, *Algebraic Topology*, Section 3.B (the homology cross product).
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

universe w

namespace TopCat

open TensorProduct

variable (k : Type w) [CommRing k] (X Y : TopCat.{w})

/-- The cross product with coefficients in a commutative ring, as a bilinear map. The
coefficient identification `k ⊗ k ≅ k` is the left unitor, so it multiplies coefficients. -/
def singularHomologyCrossBilinear (p q n : ℕ) (h : p + q = n) :
    ((singularChains k).obj X).homology p →ₗ[k]
      ((singularChains k).obj Y).homology q →ₗ[k]
        ((singularChains k).obj (of (X × Y))).homology n :=
  TensorProduct.curry (singularHomologyCross X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q n h ≫
    ((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ _)).hom).app (X ⊗ Y)).hom

/-- The bilinear cross product is the categorical cross product followed by the coefficient
identification `k ⊗ k ≅ k`. -/
theorem singularHomologyCrossBilinear_apply (p q n : ℕ) (h : p + q = n)
    (a : ((singularChains k).obj X).homology p)
    (b : ((singularChains k).obj Y).homology q) :
    singularHomologyCrossBilinear k X Y p q n h a b =
      ((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ _)).hom).app (X ⊗ Y)
        (singularHomologyCross X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q n h (a ⊗ₜ b)) := (rfl)

variable {X Y} {X' Y' : TopCat.{w}}

/-- Naturality of the bilinear cross product in both spaces. -/
theorem singularHomologyCrossBilinear_naturality (f : X ⟶ X') (g : Y ⟶ Y')
    (p q n : ℕ) (h : p + q = n)
    (a : ((singularChains k).obj X).homology p)
    (b : ((singularChains k).obj Y).homology q) :
    ContinuousMap.singularHomologyMap k n (f.hom.prodMap g.hom)
        (singularHomologyCrossBilinear k X Y p q n h a b) =
      singularHomologyCrossBilinear k X' Y' p q n h
        (ContinuousMap.singularHomologyMap k p f.hom a)
        (ContinuousMap.singularHomologyMap k q g.hom b) := by
  have hn := singularHomologyCross_naturality_assoc f g (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q n h
    (((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ _)).hom).app (X' ⊗ Y'))
  rw [NatTrans.naturality] at hn
  -- The categorical coefficient unit is `ModuleCat.of k k`, so its homology objects and
  -- induced maps are precisely those of `singularChains k` and `singularHomologyMap`.
  -- Give the inputs that presentation here so the categorical tensor evaluation lemma matches.
  let a' : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj X := a
  let b' : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ _)).obj Y := b
  have he := (congrArg (fun t ↦ t (a' ⊗ₜ[k] b')) hn).symm
  simp only [CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at he
  simp only [singularHomologyCrossBilinear_apply]
  -- TopCat's cartesian monoidal structure defines `X ⊗ Y` as `TopCat.of (X × Y)`
  -- and `f ⊗ g` as `TopCat.ofHom (f.hom.prodMap g.hom)`. This identification accounts
  -- for the remaining definitional equality between the two induced homology maps.
  convert he using 1
  rfl

/-- Naturality of the bilinear cross product in the second space, with the first space fixed. -/
theorem singularHomologyCrossBilinear_naturality_right {A B B' : Type w} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace B'] (g : C(B, B')) (p q n : ℕ) (h : p + q = n)
    (a : ((singularChains k).obj (of A)).homology p)
    (b : ((singularChains k).obj (of B)).homology q) :
    ContinuousMap.singularHomologyMap k n ((ContinuousMap.id A).prodMap g)
        (singularHomologyCrossBilinear k (of A) (of B) p q n h a b) =
      singularHomologyCrossBilinear k (of A) (of B') p q n h a
        (ContinuousMap.singularHomologyMap k q g b) := by
  simpa only [hom_id, hom_ofHom, ContinuousMap.singularHomologyMap_id] using
    singularHomologyCrossBilinear_naturality k (𝟙 (of A)) (ofHom g) p q n h a b

/-- **The cross product with the class of a point.** For `a ∈ Hₚ(A; k)`, a point `y` of `B` and
`r ∈ k`, the cross product `a × r[y]` is `r` times the image of `a` under the inclusion
`A → A × B`, `x ↦ (x, y)`. -/
@[simp]
theorem singularHomologyCrossBilinear_singularHomology₀Section {A B : Type w}
    [TopologicalSpace A] [TopologicalSpace B] (p : ℕ)
    (a : ((singularChains k).obj (of A)).homology p) (y : B) (r : k) :
    singularHomologyCrossBilinear k (of A) (of B) p 0 p (add_zero p) a
        (singularHomology₀Section (ModuleCat.of k k) (X := of B) y r) =
      r • ContinuousMap.singularHomologyMap k p ⟨fun x ↦ (x, y), by fun_prop⟩ a := by
  -- The class of `y` weighted by `r` is `r` times the class weighted by `1`.
  have hr : (singularHomology₀Section (ModuleCat.of k k) (X := of B) y).hom r =
      r • (singularHomology₀Section (ModuleCat.of k k) (X := of B) y).hom 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hr]
  -- `erw`: the class of `y` is typed by the singular homology functor, which unfolds to the
  -- homology of `singularChains k`, the domain of the bilinear cross product.
  erw [map_smul]
  congr 1
  -- With weight `1`, the cross product with the class of `y` is the coefficient map
  -- `k ≅ k ⊗ k`, `r ↦ r ⊗ 1`, followed by the inclusion; the coefficient identification
  -- `k ⊗ k ≅ k` of the bilinear cross product undoes that coefficient map.
  have h := singularHomology₀Section_singularHomologyCross (of A) (of B) (𝟙_ (ModuleCat.{w} k))
    (𝟙_ (ModuleCat.{w} k)) p y (𝟙 _)
  rw [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  have h' := h =≫ ((singularHomologyFunctor _ p).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app
    (of A ⊗ of B)
  simp only [Category.assoc] at h'
  rw [NatTrans.naturality, ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp,
    unitors_equal, Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h'
  have ha := congrArg (fun f ↦ f.hom a) h'
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at ha
  dsimp only [Function.comp] at ha
  refine (singularHomologyCrossBilinear_apply _ _ _ _ _ _ _ _ _).trans ?_
  rw [unitors_equal]
  -- `erw`: the unitor and whiskering of `ModuleCat` are applied to classes typed by the singular
  -- homology functor, which unfold to the homology of `singularChains k`.
  erw [ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at ha
  exact ha

/-- **Graded commutativity of the bilinear cross product**: the swap `A × B → B × A` sends the
cross product `a × b` of `a ∈ Hₚ(A; k)` and `b ∈ H_q(B; k)` to `(-1)^(p q) b × a`. -/
@[simp]
theorem singularHomologyMap_prodSwap_singularHomologyCrossBilinear {A B : Type w}
    [TopologicalSpace A] [TopologicalSpace B] (p q n : ℕ) (h : p + q = n)
    (a : ((singularChains k).obj (of A)).homology p)
    (b : ((singularChains k).obj (of B)).homology q) :
    ContinuousMap.singularHomologyMap k n (ContinuousMap.prodSwap : C(A × B, B × A))
        (singularHomologyCrossBilinear k (of A) (of B) p q n h a b) =
      ((-1 : ℤ) ^ (p * q)) •
        singularHomologyCrossBilinear k (of B) (of A) q p n (by omega) b a := by
  -- the swap is the braiding of the cartesian monoidal structure of `TopCat`
  have hβ : (β_ (of A) (of B)).hom = ofHom (ContinuousMap.prodSwap : C(A × B, B × A)) := rfl
  have hswap := ConcreteCategory.congr_hom
    (singularHomologyCross_comp_map_leftUnitor_comp_map_braiding (C := ModuleCat.{w} k)
      (of A) (of B) p q n h) (a ⊗ₜ b)
  rw [hβ] at hswap
  simp only [ModuleCat.hom_zsmul] at hswap
  rw [singularHomologyCrossBilinear_apply, singularHomologyCrossBilinear_apply,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact hswap

section Assoc

variable (X Y Z : TopCat.{w}) {p q r pq qr n : ℕ}
  (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)

/-- Associativity of the homology cross product, with the coefficients `k ⊗ k` identified with `k`
after each product. -/
private theorem singularHomologyCross_leftUnitor_assoc :
    (singularHomologyCross X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q pq hpq ≫
          ((singularHomologyFunctor (ModuleCat.{w} k) pq).map (λ_ (𝟙_ _)).hom).app (X ⊗ Y)) ▷
          ((singularHomologyFunctor (ModuleCat.{w} k) r).obj (𝟙_ _)).obj Z ≫
        singularHomologyCross (X ⊗ Y) Z (𝟙_ _) (𝟙_ _) pq r n hn ≫
        ((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ _)).hom).app ((X ⊗ Y) ⊗ Z) ≫
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ _)).map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫
        ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ _)).obj X ◁
          (singularHomologyCross Y Z (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) q r qr hqr ≫
            ((singularHomologyFunctor (ModuleCat.{w} k) qr).map (λ_ (𝟙_ _)).hom).app (Y ⊗ Z)) ≫
        singularHomologyCross X (Y ⊗ Z) (𝟙_ _) (𝟙_ _) p qr n hn' ≫
        ((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ _)).hom).app
          (X ⊗ (Y ⊗ Z)) := by
  have h₁ := singularHomologyCross_coefficient_naturality (X ⊗ Y) Z
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom (𝟙 (𝟙_ (ModuleCat.{w} k))) pq r n hn
  have h₂ := singularHomologyCross_coefficient_naturality X (Y ⊗ Z)
    (𝟙 (𝟙_ (ModuleCat.{w} k))) (λ_ (𝟙_ (ModuleCat.{w} k))).hom p qr n hn'
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, tensorHom_id, tensorHom_id] at h₁
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, id_tensorHom, id_tensorHom] at h₂
  have hc : (α_ (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) (𝟙_ _)).hom ≫
      𝟙_ (ModuleCat.{w} k) ◁ (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ (λ_ (𝟙_ _)).hom =
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom ▷ 𝟙_ _ ≫ (λ_ (𝟙_ _)).hom := by
    rw [triangle_assoc, unitors_equal]
  rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc, reassoc_of% h₁,
    reassoc_of% h₂, ← singularHomologyCross_assoc_assoc X Y Z _ _ _ p q r pq qr n hpq hqr hn hn',
    NatTrans.naturality_assoc, NatTrans.naturality]
  simp only [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, hc]

/-- **Associativity of the bilinear cross product**: the homeomorphism `(A × B) × C ≃ A × (B × C)`
sends `(a × b) × c` to `a × (b × c)`, with no sign. -/
theorem singularHomologyMap_prodAssoc_singularHomologyCrossBilinear {A B C : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (a : ((singularChains k).obj (of A)).homology p)
    (b : ((singularChains k).obj (of B)).homology q)
    (c : ((singularChains k).obj (of C)).homology r) :
    ContinuousMap.singularHomologyMap k n ⟨Homeomorph.prodAssoc A B C, by fun_prop⟩
        (singularHomologyCrossBilinear k (of (A × B)) (of C) pq r n hn
          (singularHomologyCrossBilinear k (of A) (of B) p q pq hpq a b) c) =
      singularHomologyCrossBilinear k (of A) (of (B × C)) p qr n hn' a
        (singularHomologyCrossBilinear k (of B) (of C) q r qr hqr b c) := by
  have h := ConcreteCategory.congr_hom
    (singularHomologyCross_leftUnitor_assoc k (of A) (of B) (of C) hpq hqr hn hn')
      ((a ⊗ₜ[k] b) ⊗ₜ[k] c)
  rw [singularHomologyCrossBilinear_apply, singularHomologyCrossBilinear_apply,
    singularHomologyCrossBilinear_apply, singularHomologyCrossBilinear_apply,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  -- The associator of the cartesian structure of `TopCat` is by definition the homeomorphism.
  exact h

end Assoc

/-- **The cross product with the class of a point in the first factor.** For a point `x` of `A`,
`r ∈ k` and `b ∈ H_q(B; k)`, the cross product `r[x] × b` is `r` times the image of `b` under the
inclusion `B → A × B`, `y ↦ (x, y)`. -/
@[simp]
theorem singularHomologyCrossBilinear_singularHomology₀Section_left {A B : Type w}
    [TopologicalSpace A] [TopologicalSpace B] (q : ℕ) (x : A) (r : k)
    (b : ((singularChains k).obj (of B)).homology q) :
    singularHomologyCrossBilinear k (of A) (of B) 0 q q (zero_add q)
        (singularHomology₀Section (ModuleCat.of k k) (X := of A) x r) b =
      r • ContinuousMap.singularHomologyMap k q ⟨fun y ↦ (x, y), by fun_prop⟩ b := by
  have h := singularHomologyMap_prodSwap_singularHomologyCrossBilinear k q 0 q (add_zero q) b
    (singularHomology₀Section (ModuleCat.of k k) (X := of A) x r)
  have hx : (ContinuousMap.prodSwap : C(B × A, A × B)).comp ⟨fun y ↦ (y, x), by fun_prop⟩ =
      ⟨fun y ↦ (x, y), by fun_prop⟩ := ContinuousMap.ext fun _ ↦ rfl
  rw [mul_zero, pow_zero, one_smul, singularHomologyCrossBilinear_singularHomology₀Section,
    map_smul, ← ContinuousMap.singularHomologyMap_comp, hx] at h
  exact h.symm

/-- **The second projection kills cross products with positive-degree classes.** For
`a ∈ Hₚ(A; k)` with `p ≠ 0` and any `b ∈ H_q(B; k)`, the image of `a × b` under the projection
`A × B → B` is zero. -/
@[simp]
theorem singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero {A B : Type w}
    [TopologicalSpace A] [TopologicalSpace B] {p q n : ℕ} (h : p + q = n) (hp : p ≠ 0)
    (a : ((singularChains k).obj (of A)).homology p)
    (b : ((singularChains k).obj (of B)).homology q) :
    ContinuousMap.singularHomologyMap k n (ContinuousMap.snd : C(A × B, B))
        (singularHomologyCrossBilinear k (of A) (of B) p q n h a b) = 0 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  let c : C(A, PUnit.{w + 1}) := ContinuousMap.const A PUnit.unit
  have hsnd : (ContinuousMap.snd : C(A × B, B)) =
      (ContinuousMap.snd : C(PUnit.{w + 1} × B, B)).comp (c.prodMap (ContinuousMap.id B)) :=
    ContinuousMap.ext fun _ ↦ rfl
  -- The homology of `singularChains k` is that of the singular homology functor with
  -- coefficients in the monoidal unit `ModuleCat.of k k`, which vanishes in positive degrees
  -- for the contractible point.
  have hc : ContinuousMap.singularHomologyMap k (p + 1) c a = 0 :=
    (ModuleCat.subsingleton_singularHomology_of_contractibleSpace (𝟙_ (ModuleCat.{w} k))
      (of PUnit.{w + 1}) p).elim _ _
  have hnat := singularHomologyCrossBilinear_naturality k (ofHom c)
    (𝟙 (of B)) (p + 1) q n h a b
  simp only [hom_ofHom, hom_id, ContinuousMap.singularHomologyMap_id, hc,
    LinearMap.map_zero₂] at hnat
  rw [hsnd, ContinuousMap.singularHomologyMap_comp, hnat, map_zero]

/-- **The first projection kills cross products with positive-degree classes.** For any
`a ∈ Hₚ(A; k)` and `b ∈ H_q(B; k)` with `q ≠ 0`, the image of `a × b` under the projection
`A × B → A` is zero. -/
@[simp]
theorem singularHomologyMap_fst_singularHomologyCrossBilinear_eq_zero {A B : Type w}
    [TopologicalSpace A] [TopologicalSpace B] {p q n : ℕ} (h : p + q = n) (hq : q ≠ 0)
    (a : ((singularChains k).obj (of A)).homology p)
    (b : ((singularChains k).obj (of B)).homology q) :
    ContinuousMap.singularHomologyMap k n (ContinuousMap.fst : C(A × B, A))
        (singularHomologyCrossBilinear k (of A) (of B) p q n h a b) = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  let c : C(B, PUnit.{w + 1}) := ContinuousMap.const B PUnit.unit
  have hfst : (ContinuousMap.fst : C(A × B, A)) =
      (ContinuousMap.fst : C(A × PUnit.{w + 1}, A)).comp ((ContinuousMap.id A).prodMap c) :=
    ContinuousMap.ext fun _ ↦ rfl
  -- As above, `H_{q+1}` of the point with coefficients in `k` vanishes.
  have hc : ContinuousMap.singularHomologyMap k (q + 1) c b = 0 :=
    (ModuleCat.subsingleton_singularHomology_of_contractibleSpace (𝟙_ (ModuleCat.{w} k))
      (of PUnit.{w + 1}) q).elim _ _
  rw [hfst, ContinuousMap.singularHomologyMap_comp, singularHomologyCrossBilinear_naturality_right,
    hc, map_zero, map_zero]

/-! ### The cross product on cycles -/

section Cycles

open HomologicalComplex
open scoped Simplicial

/-- **The cross product of singular chains** with coefficients in a commutative ring, as a bilinear
map: the Eilenberg--Mac Lane shuffle product of a `p`-chain of `X` and a `q`-chain of `Y`, a chain
of `X × Y` of degree `n = p + q`, with the coefficient identification `k ⊗ k ≅ k`. It is the chain
map `TauCeti.singularCrossProduct` in bidegree `(p, q)`, and it computes the cross product of
homology classes (`TopCat.singularHomologyCrossBilinear_homologyπ`). -/
def singularChainsCross (X Y : TopCat.{w}) (p q n : ℕ) (h : p + q = n) :
    ((singularChains k).obj X).X p →ₗ[k] ((singularChains k).obj Y).X q →ₗ[k]
      ((singularChains k).obj (of (X × Y))).X n :=
  TensorProduct.curry (ιTensorObj ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k)))
      ((toSSet.obj Y).chainComplex (𝟙_ (ModuleCat.{w} k))) p q n h ≫
    (singularCrossProduct k X Y).f n).hom

variable {k}

/-- The cross product of singular chains is the simplicial cross product
(`TauCeti.singularCrossProduct`, the shuffle map followed by the coefficient identification
`k ⊗ k ≅ k`) on the summand of bidegree `(p, q)`. -/
theorem singularChainsCross_apply {p q n : ℕ} (h : p + q = n) (a : ((singularChains k).obj X).X p)
    (b : ((singularChains k).obj Y).X q) :
    singularChainsCross k X Y p q n h a b =
      (ιTensorObj ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k)))
          ((toSSet.obj Y).chainComplex (𝟙_ (ModuleCat.{w} k))) p q n h ≫
        (singularCrossProduct k X Y).f n).hom (a ⊗ₜ b) :=
  (rfl)

/-- **The cross product of two singular simplices.** The cross product of the chains of a singular
`p`-simplex `x` of `X` and a singular `q`-simplex `y` of `Y` is the shuffle chain of
`Δ[p] × Δ[q]` (`SSet.shuffleChain`), pushed forward along the map classifying the pair `(x, y)`,
with the coefficient identification `k ⊗ k ≅ k`. -/
theorem singularChainsCross_simplexChain {p q n : ℕ} (h : p + q = n) (x : (toSSet.obj X) _⦋p⦌)
    (y : (toSSet.obj Y) _⦋q⦌) :
    singularChainsCross k X Y p q n h (simplexChain x 1) (simplexChain y 1) =
      (SSet.shuffleChain (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ _) p q n h ≫
        (SSet.chainComplexMap ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y) ≫
          Functor.LaxMonoidal.μ toSSet X Y) (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ _)).f n ≫
        (((SSet.chainComplexFunctor (ModuleCat.{w} k)).map
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (toSSet.obj (X ⊗ Y))).f n).hom
        ((1 : k) ⊗ₜ (1 : k)) := by
  rw [singularChainsCross_apply, singularCrossProduct_def]
  -- The tensor product of the chains of `x` and `y` is by definition the image of `1 ⊗ 1` under
  -- the tensor product of the two simplex inclusions.
  exact congrArg (fun f ↦ (f ≫ (((SSet.chainComplexFunctor (ModuleCat.{w} k)).map
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (toSSet.obj (X ⊗ Y))).f n).hom ((1 : k) ⊗ₜ (1 : k)))
    (ιChainComplex_tensorHom_ιChainComplex_shuffle_f (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) x y h)

/-- **The shuffle product with a `1`-simplex.** The cross product of a singular `p`-simplex `x`
with a singular `1`-simplex `y` is the signed sum `∑ᵣ (-1)^(p + r) (sᵣ x, αᵣ^* y)` over the `p + 1`
nondegenerate simplices of the prism `Δ[p] × Δ[1]`, where `sᵣ` is a degeneracy and
`αᵣ : ⦋p + 1⦌ ⟶ ⦋1⦌` sends the vertices `0, …, r` to `0` and the other ones to `1`. -/
theorem singularChainsCross_simplexChain_one {p : ℕ} (x : (toSSet.obj X) _⦋p⦌)
    (y : (toSSet.obj Y) _⦋1⦌) :
    singularChainsCross k X Y p 1 (p + 1) rfl (simplexChain x 1) (simplexChain y 1) =
      ∑ r : Fin (p + 1), (-1 : ℤ) ^ (p + (r : ℕ)) •
        simplexChain (X := of (X × Y)) ((Functor.LaxMonoidal.μ toSSet X Y).app _
          (((toSSet.obj X).σ r x,
            (toSSet.obj Y).map (SSet.stdSimplex.objEquiv
              (SSet.stdSimplex.objMk₁.{w} r.succ.castSucc)).op y) :
            (toSSet.obj X ⊗ toSSet.obj Y) _⦋p + 1⦌)) (1 : k) := by
  rw [singularChainsCross_simplexChain, SSet.shuffleChain_right_interval]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp,
    SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_chainComplexFunctor_map_app_f]
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  refine congrArg _ ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- `erw` is needed because the tensor products of `ModuleCat` are not syntactically
  -- `TensorProduct`.
  erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul]
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    SSet.prodStdSimplex₁.yonedaEquiv_symm_tensorHom_app_nonDegenerateEquiv]
  -- Both sides are now the chain of the same simplex, which `simplexChain` abbreviates.
  rfl

/-- For cycles `z` and `z'`, the cycle of `X × Y` computing the cross product of their classes lies
over the cross product of the chains of `z` and `z'`. -/
private theorem iCycles_cyclesMap_cyclesCross {p q n : ℕ} (h : p + q = n)
    (z : ((singularChains k).obj X).cycles p) (z' : ((singularChains k).obj Y).cycles q) :
    ((singularChains k).obj (of (X × Y))).iCycles n
        ((cyclesMap (singularCrossProduct k X Y) n).hom
          ((cyclesCross ((singularChains k).obj X) ((singularChains k).obj Y) p q n h).hom
            (z ⊗ₜ z'))) =
      singularChainsCross k X Y p q n h (((singularChains k).obj X).iCycles p z)
        (((singularChains k).obj Y).iCycles q z') := by
  have hcomp : cyclesCross ((singularChains k).obj X) ((singularChains k).obj Y) p q n h ≫
        cyclesMap (singularCrossProduct k X Y) n ≫ iCycles _ n =
      (iCycles _ p ⊗ₘ iCycles _ q) ≫ ιTensorObj _ _ p q n h ≫ (singularCrossProduct k X Y).f n := by
    rw [cyclesMap_i]
    exact cyclesCross_iCycles_assoc _ _ p q n h _
  rw [singularChainsCross_apply]
  exact congrArg (fun f ↦ f.hom (z ⊗ₜ z')) hcomp

/-- The cross product of the chains of two singular cycles is a cycle. -/
theorem singularChains_d_singularChainsCross_iCycles {p q n : ℕ} (h : p + q = n) (m : ℕ)
    (z : ((singularChains k).obj X).cycles p) (z' : ((singularChains k).obj Y).cycles q) :
    ((singularChains k).obj (of (X × Y))).d n m
      (singularChainsCross k X Y p q n h (((singularChains k).obj X).iCycles p z)
        (((singularChains k).obj Y).iCycles q z')) = 0 := by
  rw [← iCycles_cyclesMap_cyclesCross]
  exact moduleCat_d_iCycles_apply _ n m _

/-- **The cross product of homology classes is computed on cycles by the shuffle product**: for
cycles `z` of `X` and `z'` of `Y`, and any cycle `c` of `X × Y` lying over the cross product of
their chains, the cross product `[z] × [z']` is `[c]`. -/
theorem singularHomologyCrossBilinear_homologyπ {p q n : ℕ} (h : p + q = n)
    (z : ((singularChains k).obj X).cycles p) (z' : ((singularChains k).obj Y).cycles q)
    (c : ((singularChains k).obj (of (X × Y))).cycles n)
    (hc : ((singularChains k).obj (of (X × Y))).iCycles n c =
      singularChainsCross k X Y p q n h (((singularChains k).obj X).iCycles p z)
        (((singularChains k).obj Y).iCycles q z')) :
    singularHomologyCrossBilinear k X Y p q n h
        (((singularChains k).obj X).homologyπ p z) (((singularChains k).obj Y).homologyπ q z') =
      ((singularChains k).obj (of (X × Y))).homologyπ n c := by
  have key := moduleCat_homologyMap_homologyCross_tmul ((singularChains k).obj X)
    ((singularChains k).obj Y) p q n h (singularCrossProduct k X Y) z z'
  -- The simplicial cross product is by definition the shuffle map followed by the coefficient
  -- identification, so its map on homology is the composite of theirs.
  have e : homologyMap (singularCrossProduct k X Y) n =
      homologyMap (shuffle X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _)) n ≫
        homologyMap (((singularChainComplexFunctor (ModuleCat.{w} k)).map
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (X ⊗ Y)) n := by
    rw [singularCrossProduct_def]
    exact homologyMap_comp _ _ n
  rw [moduleCat_iCycles_injective _ _ ((iCycles_cyclesMap_cyclesCross h z z').trans hc.symm),
    e] at key
  rw [singularHomologyCrossBilinear_apply, singularHomologyCross_def]
  -- The cross product is by definition the algebraic one followed by the shuffle map and the
  -- coefficient identification.
  exact key

end Cycles

/-! ### The cross product of two classes of degree one -/

section OneOne

open HomologicalComplex
open scoped Simplicial

variable {k} {A B : Type w} [TopologicalSpace A] [TopologicalSpace B]

/-- The shuffle product of two singular `1`-simplices `x` of `A` and `y` of `B`: the singular
`2`-chain `(s₁ x, s₀ y) - (s₀ x, s₁ y)` of `A × B`. Read on the unit square, it is the sum of the
two triangles below and above the diagonal, the second with a negative sign. -/
noncomputable def shuffleChainOneOne (x : (toSSet.obj (of A)) _⦋1⦌)
    (y : (toSSet.obj (of B)) _⦋1⦌) : ((singularChains k).obj (of (A × B))).X 2 :=
  simplexChain ((Functor.LaxMonoidal.μ toSSet (of A) (of B)).app _
      (((toSSet.obj (of A)).σ 1 x, (toSSet.obj (of B)).σ 0 y) :
        (toSSet.obj (of A) ⊗ toSSet.obj (of B)) _⦋2⦌)) 1 -
    simplexChain ((Functor.LaxMonoidal.μ toSSet (of A) (of B)).app _
      (((toSSet.obj (of A)).σ 0 x, (toSSet.obj (of B)).σ 1 y) :
        (toSSet.obj (of A) ⊗ toSSet.obj (of B)) _⦋2⦌)) 1

/-- The shuffle product of two singular `1`-simplices is `(s₁ x, s₀ y) - (s₀ x, s₁ y)`. -/
theorem shuffleChainOneOne_def (x : (toSSet.obj (of A)) _⦋1⦌) (y : (toSSet.obj (of B)) _⦋1⦌) :
    shuffleChainOneOne (k := k) x y =
      simplexChain ((Functor.LaxMonoidal.μ toSSet (of A) (of B)).app _
          (((toSSet.obj (of A)).σ 1 x, (toSSet.obj (of B)).σ 0 y) :
            (toSSet.obj (of A) ⊗ toSSet.obj (of B)) _⦋2⦌)) 1 -
        simplexChain ((Functor.LaxMonoidal.μ toSSet (of A) (of B)).app _
          (((toSSet.obj (of A)).σ 0 x, (toSSet.obj (of B)).σ 1 y) :
            (toSSet.obj (of A) ⊗ toSSet.obj (of B)) _⦋2⦌)) 1 :=
  (rfl)

/-- The cross product of the chains of two singular `1`-simplices is their shuffle product
`(s₁ x, s₀ y) - (s₀ x, s₁ y)`. -/
theorem singularChainsCross_simplexChain_one_one (x : (toSSet.obj (of A)) _⦋1⦌)
    (y : (toSSet.obj (of B)) _⦋1⦌) :
    singularChainsCross k (of A) (of B) 1 1 2 rfl (simplexChain x 1) (simplexChain y 1) =
      shuffleChainOneOne x y := by
  rw [shuffleChainOneOne_def]
  -- The vertex maps `⦋2⦌ ⟶ ⦋1⦌` of the two prism simplices are the degeneracies `s₁` and `s₀`.
  have h₀ : SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{w} (1 : Fin 2).succ.castSucc) =
      SimplexCategory.σ (0 : Fin 2) := by
    ext i : 3
    fin_cases i <;> rfl
  have h₁ : SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{w} (0 : Fin 2).succ.castSucc) =
      SimplexCategory.σ (1 : Fin 2) := by
    ext i : 3
    fin_cases i <;> rfl
  -- After folding the vertex maps into the degeneracies `SimplicialObject.σ`, the two sides differ
  -- only in writing the degree of the prism simplices as `1 + 1` instead of `2`.
  refine (singularChainsCross_simplexChain_one x y).trans <| (Fin.sum_univ_two _).trans <|
    (add_comm _ _).trans <| (congrArg₂ (· + ·) ?_ ?_).trans (sub_eq_add_neg _ _).symm
  · rw [show (-1 : ℤ) ^ (1 + ((1 : Fin 2) : ℕ)) = 1 by norm_num, one_smul, h₀,
      ← SimplicialObject.σ]
    rfl
  · rw [show (-1 : ℤ) ^ (1 + ((0 : Fin 2) : ℕ)) = -1 by norm_num, neg_one_smul, h₁,
      ← SimplicialObject.σ]
    rfl

/-- The shuffle product of two singular `1`-simplices whose chains are cycles is a cycle. -/
theorem singularChains_d_shuffleChainOneOne {x : (toSSet.obj (of A)) _⦋1⦌}
    {y : (toSSet.obj (of B)) _⦋1⦌}
    (hx : ((singularChains k).obj (of A)).d 1 0 (simplexChain x 1) = 0)
    (hy : ((singularChains k).obj (of B)).d 1 0 (simplexChain y 1) = 0) :
    ((singularChains k).obj (of (A × B))).d 2 1 (shuffleChainOneOne (k := k) x y) = 0 := by
  have h := singularChains_d_singularChainsCross_iCycles (n := 2) rfl 1
    (moduleCatCyclesMk _ _ 0 (ChainComplex.next_nat_succ 0) hx)
    (moduleCatCyclesMk _ _ 0 (ChainComplex.next_nat_succ 0) hy)
  rwa [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk,
    singularChainsCross_simplexChain_one_one] at h

/-- **The cross product of two classes of degree one** is the class of the shuffle product: for
cycles `z` of `A` and `z'` of `B` lying over the chains of singular `1`-simplices `x` and `y`, and
any cycle `c` of `A × B` lying over the shuffle product `(s₁ x, s₀ y) - (s₀ x, s₁ y)`, the cross
product `[z] × [z']` is `[c]`. -/
theorem singularHomologyCrossBilinear_homologyπ_one_one {x : (toSSet.obj (of A)) _⦋1⦌}
    {y : (toSSet.obj (of B)) _⦋1⦌} (z : ((singularChains k).obj (of A)).cycles 1)
    (hz : ((singularChains k).obj (of A)).iCycles 1 z = simplexChain x 1)
    (z' : ((singularChains k).obj (of B)).cycles 1)
    (hz' : ((singularChains k).obj (of B)).iCycles 1 z' = simplexChain y 1)
    (c : ((singularChains k).obj (of (A × B))).cycles 2)
    (hc : ((singularChains k).obj (of (A × B))).iCycles 2 c = shuffleChainOneOne x y) :
    singularHomologyCrossBilinear k (of A) (of B) 1 1 2 rfl
        (((singularChains k).obj (of A)).homologyπ 1 z)
        (((singularChains k).obj (of B)).homologyπ 1 z') =
      ((singularChains k).obj (of (A × B))).homologyπ 2 c :=
  singularHomologyCrossBilinear_homologyπ rfl z z' c
    (by rw [hc, hz, hz', singularChainsCross_simplexChain_one_one])

end OneOne

end TopCat

namespace TauCeti

section ModuleCoefficients

variable {k : Type w} [CommRing k] (R S : ModuleCat.{w} k) {Y : Type w} [TopologicalSpace Y]

/-- **Naturality of the cross product**, on pure tensors: for maps `f : X → X'` and `g : Y → Y'`,
`(f × g)_*(α × β) = f_* α × g_* β`. -/
theorem homologyMap_prodMap_singularHomologyCross_tmul {X X' Y' : Type w} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y'] (f : C(X, X')) (g : C(Y, Y')) {i j n : ℕ}
    (h : i + j = n) (α : ((TopCat.toSSet.obj (TopCat.of X)).homology R i : ModuleCat.{w} k))
    (β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)) :
    (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (f.prodMap g))) (R ⊗ S) n).hom
        ((TopCat.singularHomologyCross (TopCat.of X) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β)) =
      (TopCat.singularHomologyCross (TopCat.of X') (TopCat.of Y') R S i j n h).hom
        ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) R i).hom α ⊗ₜ
          (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom g)) S j).hom β) := by
  -- Both maps send `(x, y)` to `(f x, g y)`.
  have hfg : TopCat.ofHom f ⊗ₘ TopCat.ofHom g = TopCat.ofHom (f.prodMap g) :=
    TopCat.ext fun _ ↦ rfl
  have := congrArg (fun φ ↦ φ.hom (α ⊗ₜ β))
    (TopCat.singularHomologyCross_naturality (TopCat.ofHom f) (TopCat.ofHom g) R S i j n h)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, hfg,
    ModuleCat.hom_tensorHom] at this
  -- `this` is the claim up to the action of `f_* ⊗ₘ g_*` on a pure tensor and the functor maps as
  -- `SSet.homologyMap`; these cannot be rewritten in `this`, whose classes are typed by the objects
  -- of the homology functor rather than by `SSet.homology`.
  exact this.symm

/-- The cross product is additive in the second factor: `α × (β - β') = α × β - α × β'`. -/
theorem singularHomologyCross_tmul_sub {X : Type w} [TopologicalSpace X] {i j n : ℕ}
    (h : i + j = n) (α : ((TopCat.toSSet.obj (TopCat.of X)).homology R i : ModuleCat.{w} k))
    (β β' : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)) :
    (TopCat.singularHomologyCross (TopCat.of X) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ (β - β')) =
      (TopCat.singularHomologyCross (TopCat.of X) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β) -
        (TopCat.singularHomologyCross (TopCat.of X) (TopCat.of Y) R S i j n h).hom (α ⊗ₜ β') :=
  -- The tensor product of `ModuleCat` is not syntactically `TensorProduct`, so `simp` does not
  -- apply `TensorProduct.tmul_sub` here.
  (congrArg _ (TensorProduct.tmul_sub _ _ _)).trans (map_sub _ _ _)

end ModuleCoefficients

end TauCeti
