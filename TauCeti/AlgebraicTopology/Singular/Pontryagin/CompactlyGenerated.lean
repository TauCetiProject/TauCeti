/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.GeneratedBy
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.Basic
public import TauCeti.Topology.Convenient.KContinuousMul

/-!
# The Pontryagin product for multiplications continuous on compactly generated spaces

The Pontryagin product on the singular homology of a topological monoid `M` is the cross product
followed by the map induced by the multiplication `M × M → M`. The multiplication of a monoid in
compactly generated spaces, such as the James reduced product, is only known to be continuous on the
compactly generated refinement `k(M × M)` (`TauCeti.KContinuousMul`). This is enough: refining the
topology does not change singular homology, so the multiplication still induces a map
`Hₙ(M × M; k) ⟶ Hₙ(M; k)` (`TauCeti.singularHomologyMapOfGeneratedBy`). This file defines the
Pontryagin product in this generality, with coefficients in a commutative ring `k`, and proves that
it is associative, unital and natural.

The product of classes pushed forward along maps `φ : k(A) ⟶ M` and `ψ : k(B) ⟶ M` is the image of
the cross product under `(x, y) ↦ φ x * ψ y`
(`TauCeti.KContinuousMul.pontryaginMul_singularHomologyMapOfGeneratedBy`). Associativity follows
from this formula and the associativity of the cross product.

## Main definitions

* `TauCeti.KContinuousMul.pontryaginMul`: the Pontryagin product as a bilinear map.

## Main results

* `TauCeti.KContinuousMul.pontryaginMul_assoc`,
  `TauCeti.KContinuousMul.pontryaginMul_singularHomology₀Section_one`,
  `TauCeti.KContinuousMul.singularHomology₀Section_one_pontryaginMul`: associativity, and the class
  of the point `1` is a two-sided unit.
* `TauCeti.KContinuousMul.singularHomologyMap_pontryaginMul`: a continuous multiplicative map
  preserves the product.
* `TauCeti.KContinuousMul.pontryaginMul_eq_topCatPontryaginMul`: on a topological monoid this is the
  product `TopCat.pontryaginMul`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Topology TensorProduct

universe u

namespace TauCeti

namespace KContinuousMul

variable (k : Type u) [CommRing k] (M : Type u) [TopologicalSpace M]

section Mul

variable [Mul M] [KContinuousMul M]

/-- **The Pontryagin product** `Hₚ(M; k) → H_q(M; k) → Hₙ(M; k)`, for `p + q = n`, of a space `M`
with a multiplication that is continuous on compactly generated spaces, as a bilinear map. -/
def pontryaginMul (p q n : ℕ) (h : p + q = n) :
    ((singularChains k).obj (TopCat.of M)).homology p →ₗ[k]
      ((singularChains k).obj (TopCat.of M)).homology q →ₗ[k]
        ((singularChains k).obj (TopCat.of M)).homology n :=
  (TopCat.singularHomologyCrossBilinear k (TopCat.of M) (TopCat.of M) p q n h).compr₂
    (singularHomologyMapOfGeneratedBy (X := TopCat.of (M × M)) (ModuleCat.of k k)
      (fun K : CompHaus.{u} ↦ K) (TopCat.ofHom (mulMap M)) n).hom

variable {k M}

/-- The Pontryagin product is the cross product followed by the map induced by the multiplication
`k(M × M) ⟶ M`. -/
theorem pontryaginMul_apply {p q n : ℕ} (h : p + q = n)
    (a : ((singularChains k).obj (TopCat.of M)).homology p)
    (b : ((singularChains k).obj (TopCat.of M)).homology q) :
    pontryaginMul k M p q n h a b =
      singularHomologyMapOfGeneratedBy (X := TopCat.of (M × M)) (ModuleCat.of k k)
        (fun K : CompHaus.{u} ↦ K) (TopCat.ofHom (mulMap M)) n
          (TopCat.singularHomologyCrossBilinear k (TopCat.of M) (TopCat.of M) p q n h a b) :=
  (rfl)

/-- **The Pontryagin product of pushed-forward classes**: for maps `φ : k(A) ⟶ M` and `ψ : k(B) ⟶ M`
out of refinements, `φ_* a · ψ_* b` is the image of the cross product `a × b` under the map
`χ : k(A × B) ⟶ M` given by `(x, y) ↦ φ x * ψ y`. -/
theorem pontryaginMul_singularHomologyMapOfGeneratedBy {A B : TopCat.{u}}
    (φ : TopCat.of (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) A) ⟶ TopCat.of M)
    (ψ : TopCat.of (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) B) ⟶ TopCat.of M)
    (χ : TopCat.of (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (A × B)) ⟶ TopCat.of M)
    (hχ : ∀ x y,
      χ ((WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) (Y := A × B)).symm (x, y)) =
      φ ((WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) (Y := A)).symm x) *
        ψ ((WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) (Y := B)).symm y))
    {p q n : ℕ} (h : p + q = n) (a : ((singularChains k).obj A).homology p)
    (b : ((singularChains k).obj B).homology q) :
    pontryaginMul k M p q n h
        (singularHomologyMapOfGeneratedBy (ModuleCat.of k k) (fun K : CompHaus.{u} ↦ K) φ p a)
        (singularHomologyMapOfGeneratedBy (ModuleCat.of k k) (fun K : CompHaus.{u} ↦ K) ψ q b) =
      singularHomologyMapOfGeneratedBy (X := TopCat.of (A × B)) (ModuleCat.of k k)
        (fun K : CompHaus.{u} ↦ K) χ n
          (TopCat.singularHomologyCrossBilinear k A B p q n h a b) := by
  let G : CompHaus.{u} → Type u := fun K ↦ K
  -- The map `(x, y) ↦ (φ x, ψ y)`.
  let θ : C(WithGeneratedByTopology G (A × B), M × M) :=
    (φ.hom.comp ((ContinuousMap.fst.comp (WithGeneratedByTopology.counit G (A × B))).toGeneratedBy
      G)).prodMk
      (ψ.hom.comp ((ContinuousMap.snd.comp (WithGeneratedByTopology.counit G
        (A × B))).toGeneratedBy G))
  have hθ (x : A) (y : B) : θ ((WithGeneratedByTopology.equiv (X := G) (Y := A × B)).symm (x, y)) =
      (φ ((WithGeneratedByTopology.equiv (X := G) (Y := A)).symm x),
        ψ ((WithGeneratedByTopology.equiv (X := G) (Y := B)).symm y)) := by
    simp only [θ, ContinuousMap.prod_eval, ContinuousMap.comp_apply,
      ContinuousMap.toGeneratedBy_apply, WithGeneratedByTopology.counit_apply,
      Equiv.apply_symm_apply, ContinuousMap.fst_apply, ContinuousMap.snd_apply]
  have h₁ := singularHomologyCrossBilinear_singularHomologyMapOfGeneratedBy G k φ ψ
    (TopCat.ofHom θ) hθ p q n h a b
  have h₂ := (ModuleCat.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
    (singularHomologyMapOfGeneratedBy_comp (X := TopCat.of (A × B)) (Y := TopCat.of (M × M))
      (ModuleCat.of k k) G (TopCat.ofHom θ) (TopCat.ofHom (mulMap M)) χ (fun z ↦ ?_) n)
    (TopCat.singularHomologyCrossBilinear k A B p q n h a b))
  · exact (pontryaginMul_apply h _ _).trans ((congrArg _ h₁).trans h₂)
  · obtain ⟨⟨x, y⟩, rfl⟩ := (WithGeneratedByTopology.equiv (X := G)).symm.surjective z
    exact (mulMap_apply _).trans ((congrArg (fun p : M × M ↦ p.1 * p.2) (hθ x y)).trans
      (hχ x y).symm)

section Naturality

variable {N : Type u} [TopologicalSpace N] [Mul N] [KContinuousMul N]

/-- **Naturality of the Pontryagin product**: a continuous multiplicative map `f` satisfies
`f_* (a · b) = f_* a · f_* b`. -/
theorem singularHomologyMap_pontryaginMul (f : C(M, N)) (hf : ∀ x y, f (x * y) = f x * f y)
    {p q n : ℕ} (h : p + q = n)
    (a : ((singularChains k).obj (TopCat.of M)).homology p)
    (b : ((singularChains k).obj (TopCat.of M)).homology q) :
    ContinuousMap.singularHomologyMap k n f (pontryaginMul k M p q n h a b) =
      pontryaginMul k N p q n h (ContinuousMap.singularHomologyMap k p f a)
        (ContinuousMap.singularHomologyMap k q f b) := by
  let G : CompHaus.{u} → Type u := fun K ↦ K
  have h₁ := TopCat.singularHomologyCrossBilinear_naturality k (TopCat.ofHom f) (TopCat.ofHom f)
    p q n h a b
  have h₂ := ConcreteCategory.congr_hom
    (singularHomologyMapOfGeneratedBy_naturality (X := TopCat.of (M × M)) (Y := TopCat.of M)
      (X' := TopCat.of (N × N)) (Y' := TopCat.of N) (ModuleCat.of k k) G
      (TopCat.ofHom (mulMap M)) (TopCat.ofHom (mulMap N)) (TopCat.ofHom (f.prodMap f))
      (TopCat.ofHom f) (fun z ↦ ?_) n)
    (TopCat.singularHomologyCrossBilinear k (TopCat.of M) (TopCat.of M) p q n h a b)
  · rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at h₁ ⊢
    exact (congrArg _ (pontryaginMul_apply h a b)).trans (((ModuleCat.comp_apply _ _ _).symm.trans
      (h₂.symm.trans (ModuleCat.comp_apply _ _ _))).trans
        ((congrArg _ h₁).trans (pontryaginMul_apply h _ _).symm))
  · exact (mulMap_apply _).trans ((hf _ _).symm.trans (congrArg f (mulMap_apply z)).symm)

end Naturality

end Mul

section Laws

variable {k M}

/-- **Associativity of the Pontryagin product**: `(a · b) · c = a · (b · c)`. -/
theorem pontryaginMul_assoc [Semigroup M] [KContinuousMul M] {p q r pq qr n : ℕ}
    (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)
    (a : ((singularChains k).obj (TopCat.of M)).homology p)
    (b : ((singularChains k).obj (TopCat.of M)).homology q)
    (c : ((singularChains k).obj (TopCat.of M)).homology r) :
    pontryaginMul k M pq r n hn (pontryaginMul k M p q pq hpq a b) c =
      pontryaginMul k M p qr n hn' a (pontryaginMul k M q r qr hqr b c) := by
  let G : CompHaus.{u} → Type u := fun K ↦ K
  -- The two triple products on the compactly generated refinements.
  let χ : C(WithGeneratedByTopology G ((M × M) × M), M) :=
    ⟨fun z ↦ (WithGeneratedByTopology.equiv z).1.1 * (WithGeneratedByTopology.equiv z).1.2 *
      (WithGeneratedByTopology.equiv z).2, by
        have h := WithGeneratedByTopology.continuous_equiv (X := G) (Y := (M × M) × M)
        exact ((continuous_fst.comp (continuous_fst.comp h)).mul_of_kContinuousMul
          (continuous_snd.comp (continuous_fst.comp h))).mul_of_kContinuousMul
            (continuous_snd.comp h)⟩
  let χ' : C(WithGeneratedByTopology G (M × (M × M)), M) :=
    ⟨fun z ↦ (WithGeneratedByTopology.equiv z).1 * ((WithGeneratedByTopology.equiv z).2.1 *
      (WithGeneratedByTopology.equiv z).2.2), by
        have h := WithGeneratedByTopology.continuous_equiv (X := G) (Y := M × (M × M))
        exact (continuous_fst.comp h).mul_of_kContinuousMul
          ((continuous_fst.comp (continuous_snd.comp h)).mul_of_kContinuousMul
            (continuous_snd.comp (continuous_snd.comp h)))⟩
  have hid (m : ℕ) (x : ((singularChains k).obj (TopCat.of M)).homology m) :
      singularHomologyMapOfGeneratedBy (ModuleCat.of k k) G
        (TopCat.ofHom (WithGeneratedByTopology.counit G M)) m x = x :=
    (ConcreteCategory.congr_hom
      (singularHomologyMapOfGeneratedBy_counit (ModuleCat.of k k) G (TopCat.of M) m) x).trans
        (ModuleCat.id_apply _ x)
  have hL := pontryaginMul_singularHomologyMapOfGeneratedBy (A := TopCat.of (M × M))
    (B := TopCat.of M) (TopCat.ofHom (mulMap M))
    (TopCat.ofHom (WithGeneratedByTopology.counit G M)) (TopCat.ofHom χ)
    (fun _ y ↦ (congrArg₂ (· * ·) (mulMap_apply _)
      (WithGeneratedByTopology.counit_apply G (WithGeneratedByTopology.equiv.symm y))).symm) hn
    (TopCat.singularHomologyCrossBilinear k (TopCat.of M) (TopCat.of M) p q pq hpq a b) c
  have hR := pontryaginMul_singularHomologyMapOfGeneratedBy (A := TopCat.of M)
    (B := TopCat.of (M × M)) (TopCat.ofHom (WithGeneratedByTopology.counit G M))
    (TopCat.ofHom (mulMap M)) (TopCat.ofHom χ')
    (fun x _ ↦ (congrArg₂ (· * ·) (WithGeneratedByTopology.counit_apply G
      (WithGeneratedByTopology.equiv.symm x)) (mulMap_apply _)).symm) hn' a
    (TopCat.singularHomologyCrossBilinear k (TopCat.of M) (TopCat.of M) q r qr hqr b c)
  have hA := TopCat.singularHomologyMap_prodAssoc_singularHomologyCrossBilinear k hpq hqr hn hn'
    a b c
  -- Rebracketing the factors carries the one triple product to the other.
  have hχ := ConcreteCategory.congr_hom
    (singularHomologyMapOfGeneratedBy_naturality (X := TopCat.of ((M × M) × M))
      (X' := TopCat.of (M × (M × M))) (ModuleCat.of k k) G (TopCat.ofHom χ) (TopCat.ofHom χ')
      (TopCat.ofHom ⟨Homeomorph.prodAssoc M M M, by fun_prop⟩) (𝟙 (TopCat.of M))
      (fun z ↦ (mul_assoc _ _ _).symm) n)
    (TopCat.singularHomologyCrossBilinear k (TopCat.of (M × M)) (TopCat.of M) pq r n hn
      (TopCat.singularHomologyCrossBilinear k (TopCat.of M) (TopCat.of M) p q pq hpq a b) c)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hχ
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at hA
  rw [hid] at hL hR
  rw [pontryaginMul_apply hpq a b, pontryaginMul_apply hqr b c]
  exact hL.trans ((hχ.symm.trans (ModuleCat.comp_apply _ _ _)).trans
    ((congrArg _ hA).trans hR.symm))

/-- The class of the point `1` is a right unit: `a · r[1] = r a` for `r ∈ k`. -/
@[simp]
theorem pontryaginMul_singularHomology₀Section_one [MulOneClass M] [KContinuousMul M] (p : ℕ)
    (a : ((singularChains k).obj (TopCat.of M)).homology p) (r : k) :
    pontryaginMul k M p 0 p (add_zero p) a
      (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of M) 1 r) = r • a := by
  have h₁ := TopCat.singularHomologyCrossBilinear_singularHomology₀Section k p a (1 : M) r
  have h₂ := ConcreteCategory.congr_hom
    (singularHomologyFunctor_map_comp_singularHomologyMapOfGeneratedBy (X := TopCat.of (M × M))
      (ModuleCat.of k k) (fun K : CompHaus.{u} ↦ K) (TopCat.ofHom (mulMap M))
      (TopCat.ofHom ⟨fun x : M ↦ (x, (1 : M)), by fun_prop⟩) (𝟙 (TopCat.of M))
      (fun x ↦ (mulMap_apply _).trans (mul_one x)) p) a
  rw [CategoryTheory.Functor.map_id] at h₂
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at h₁
  exact (pontryaginMul_apply _ _ _).trans ((congrArg _ h₁).trans ((map_smul _ r _).trans
    (congrArg (r • ·) ((ModuleCat.comp_apply _ _ _).symm.trans
      (h₂.trans (ModuleCat.id_apply _ _))))))

/-- The class of the point `1` is a left unit: `r[1] · b = r b` for `r ∈ k`. -/
@[simp]
theorem singularHomology₀Section_one_pontryaginMul [MulOneClass M] [KContinuousMul M] (q : ℕ)
    (r : k)
    (b : ((singularChains k).obj (TopCat.of M)).homology q) :
    pontryaginMul k M 0 q q (zero_add q)
      (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of M) 1 r) b = r • b := by
  have h₁ := TopCat.singularHomologyCrossBilinear_singularHomology₀Section_left k q (1 : M) r b
  have h₂ := ConcreteCategory.congr_hom
    (singularHomologyFunctor_map_comp_singularHomologyMapOfGeneratedBy (X := TopCat.of (M × M))
      (ModuleCat.of k k) (fun K : CompHaus.{u} ↦ K) (TopCat.ofHom (mulMap M))
      (TopCat.ofHom ⟨fun x : M ↦ ((1 : M), x), by fun_prop⟩) (𝟙 (TopCat.of M))
      (fun x ↦ (mulMap_apply _).trans (one_mul x)) q) b
  rw [CategoryTheory.Functor.map_id] at h₂
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at h₁
  exact (pontryaginMul_apply _ _ _).trans ((congrArg _ h₁).trans ((map_smul _ r _).trans
    (congrArg (r • ·) ((ModuleCat.comp_apply _ _ _).symm.trans
      (h₂.trans (ModuleCat.id_apply _ _))))))

/-- On a topological monoid, this Pontryagin product is `TopCat.pontryaginMul`. -/
theorem pontryaginMul_eq_topCatPontryaginMul [Monoid M] [ContinuousMul M] {p q n : ℕ}
    (h : p + q = n) :
    pontryaginMul k M p q n h = TopCat.pontryaginMul k (TopCat.of M) p q n h := by
  let G : CompHaus.{u} → Type u := fun K ↦ K
  let m : C(M × M, M) := ⟨fun p ↦ p.1 * p.2, continuous_mul⟩
  have hm : MonObj.mul (X := TopCat.of M) = TopCat.ofHom m := TopCat.ext TopCat.of_mul_apply
  -- `mulMap M` is the identity `k(M × M) ⟶ M × M` followed by the multiplication
  have hM : TopCat.ofHom (mulMap M) = TopCat.ofHom (WithGeneratedByTopology.counit G (M × M)) ≫
      TopCat.ofHom m :=
    TopCat.ext fun z ↦ (mulMap_apply z).trans (congrArg m
      (WithGeneratedByTopology.counit_apply (X := M × M) G z)).symm
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  have h₁ := ConcreteCategory.congr_hom (singularHomologyMapOfGeneratedBy_counit_comp
    (X := TopCat.of (M × M)) (ModuleCat.of k k) G (TopCat.ofHom m) n)
      (TopCat.singularHomologyCrossBilinear k (TopCat.of M) (TopCat.of M) p q n h a b)
  have h₂ := ConcreteCategory.congr_hom
    (TopCat.pontryaginProduct_def (TopCat.of M) (𝟙_ (ModuleCat.{u} k)) p q n h) (a ⊗ₜ b)
  rw [MonObj.mul_def, hm] at h₂
  rw [← hM, TopCat.singularHomologyCrossBilinear_apply] at h₁
  exact ((pontryaginMul_apply h a b).trans (congrArg _
    (TopCat.singularHomologyCrossBilinear_apply k _ _ p q n h a b))).trans (h₁.trans
      ((h₂.trans ((ModuleCat.comp_apply _ _ _).trans (ModuleCat.comp_apply _ _ _))).symm.trans
        (TopCat.pontryaginMul_apply p q n h a b).symm))

end Laws

end KContinuousMul

end TauCeti
