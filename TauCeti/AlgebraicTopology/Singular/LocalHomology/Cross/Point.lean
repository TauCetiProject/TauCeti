/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Left
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.AlgebraicTopology.Cohomology.Local.Product
import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Assoc
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Assoc
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Cubical
import TauCeti.Geometry.Manifold.CoordinateBall

/-!
# The local cross product at points

For local homology classes `a ∈ Hₚ(M, M ∖ {x}; ℤ)` and `b ∈ H_q(N, N ∖ {y}; ℤ)`, the local cross
product `a × b` is a class of `M × N` at `(x, y)`. This file reads it in every degree `d` with
`p + q = d` (`TauCeti.localHomologyPointCross`). Iterated products such as `(a × b) × c` and
`a × (b × c)` then live in the same group, although the degrees `(p + q) + r` and `p + (q + r)` are
only propositionally equal, and the identities between them are plain equations:

* the product is natural for maps of the two factors
  (`TauCeti.localHomologyMap_prodMap_localHomologyPointCross`);
* it is associative (`TauCeti.localHomologyMap_prodAssoc_localHomologyPointCross`);
* it is graded commutative at points of manifolds, in the dimensions of the manifolds: the exchange
  of the factors carries `a × b` to `(-1) ^ (p * q)` times `b × a`
  (`TauCeti.localHomologyMap_prodSwap_localHomologyPointCross`);
* the product with a local orientation, on either side, is injective
  (`TauCeti.IsLocalOrientation.localHomologyPointCross_right_injective`,
  `TauCeti.IsLocalOrientation.localHomologyPointCross_left_injective`).

Graded commutativity is known for the cross product of absolute classes
(`TopCat.singularHomologyMap_prodSwap_singularHomologyCrossBilinear`). A coordinate ball embeds
openly in a space in which every local class at the centre, in the degree of the dimension, is the
image of an absolute class
(`TauCeti.exists_isOpenEmbedding_span_singularHomologyπ_uliftInt_eq_top`), and by excision the
identity may be checked there.

## Main definitions

* `TauCeti.localHomologyPointCross`: the local cross product at points, in any degree equal to the
  sum of the degrees of the factors.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations) and Section 3.B (the cross product and its graded commutativity).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set Topology

namespace TauCeti

variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {x : M} {y : N} {z : P} {p q r d : ℕ}

/-- **The local cross product at points.** For classes `a ∈ Hₚ(M, M ∖ {x}; ℤ)` and
`b ∈ H_q(N, N ∖ {y}; ℤ)`, the class `a × b` of `M × N` at `(x, y)`, read in a degree `d = p + q`. -/
def localHomologyPointCross (h : p + q = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({(x, y)} : Set (M × N)) d :=
  eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
    ({(x, y)} : Set (M × N))) h) (localHomologyCrossLeft x a q y b)

/-- In degree `p + q` the product is the local cross product with the fixed class `a`. -/
lemma localHomologyPointCross_rfl
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyPointCross rfl a b = localHomologyCrossLeft x a q y b := by
  simp [localHomologyPointCross]

/-- The product in degree `d` is the local cross product with the fixed class `a`, read along
`p + q = d`. -/
lemma localHomologyPointCross_eq_eqToHom (h : p + q = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyPointCross h a b = eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ({(x, y)} : Set (M × N))) h)
        (localHomologyCrossLeft x a q y b) :=
  (rfl)

/-- The product is additive in the first class. -/
@[simp]
lemma localHomologyPointCross_add_left (h : p + q = d)
    (a a' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyPointCross h (a + a') b =
      localHomologyPointCross h a b + localHomologyPointCross h a' b := by
  subst h
  simp only [localHomologyPointCross_rfl, localHomologyCrossLeft_add, ModuleCat.hom_add,
    LinearMap.add_apply]

/-- The product is additive in the second class. -/
@[simp]
lemma localHomologyPointCross_add_right (h : p + q = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b b' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyPointCross h a (b + b') =
      localHomologyPointCross h a b + localHomologyPointCross h a b' := by
  subst h
  simp only [localHomologyPointCross_rfl, map_add]

/-- Reversing the first class reverses the product. -/
@[simp]
lemma localHomologyPointCross_neg_left (h : p + q = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyPointCross h (-a) b = -localHomologyPointCross h a b := by
  subst h
  simp only [localHomologyPointCross_rfl, localHomologyCrossLeft_neg, ModuleCat.hom_neg,
    LinearMap.neg_apply]

/-- Reversing the second class reverses the product. -/
@[simp]
lemma localHomologyPointCross_neg_right (h : p + q = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyPointCross h a (-b) = -localHomologyPointCross h a b := by
  subst h
  simp only [localHomologyPointCross_rfl, map_neg]

/-- An integer multiple of the first class multiplies the product by the same integer. -/
@[simp]
lemma localHomologyPointCross_zsmul_left (h : p + q = d) (c : ℤ)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyPointCross h (c • a) b = c • localHomologyPointCross h a b := by
  subst h
  simp [localHomologyPointCross_rfl]

/-- An integer multiple of the second class multiplies the product by the same integer. -/
@[simp]
lemma localHomologyPointCross_zsmul_right (h : p + q = d) (c : ℤ)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyPointCross h a (c • b) = c • localHomologyPointCross h a b := by
  subst h
  rw [localHomologyPointCross_rfl, localHomologyPointCross_rfl, map_zsmul]

/-- **Naturality.** The map of local homology induced by `f × g` carries `a × b` to
`f_* a × g_* b`. -/
lemma localHomologyMap_prodMap_localHomologyPointCross {M' N' : Type} [TopologicalSpace M']
    [TopologicalSpace N'] (f : C(M, M')) (g : C(N, N')) {x' : M'} {y' : N'}
    (hf : f ⁻¹' {x'} ⊆ {x}) (hg : g ⁻¹' {y'} ⊆ {y})
    (hfg : f.prodMap g ⁻¹' {(x', y')} ⊆ {(x, y)}) (h : p + q = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMap g) hfg d
        (localHomologyPointCross h a b) =
      localHomologyPointCross h (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf p a)
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg q b) := by
  subst h
  rw [localHomologyPointCross_rfl, localHomologyPointCross_rfl]
  exact ConcreteCategory.congr_hom (localHomologyCrossLeft_comp_localHomologyMap x f g hf hg a q
    hfg) b

/-- Naturality in the first factor. -/
lemma localHomologyMap_prodMap_id_localHomologyPointCross {M' : Type} [TopologicalSpace M']
    (f : C(M, M')) {x' : M'} (hf : f ⁻¹' {x'} ⊆ {x})
    (hf' : f.prodMap (.id N) ⁻¹' {(x', y)} ⊆ {(x, y)}) (h : p + q = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMap (.id N)) hf' d
        (localHomologyPointCross h a b) =
      localHomologyPointCross h (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf p a) b := by
  have hid : ContinuousMap.id N ⁻¹' {y} ⊆ {y} := subset_rfl
  rw [localHomologyMap_prodMap_localHomologyPointCross f (.id N) hf hid,
    localHomologyMap_eq_id _ rfl hid, ConcreteCategory.id_apply]

/-- Naturality in the second factor. -/
lemma localHomologyMap_id_prodMap_localHomologyPointCross {N' : Type} [TopologicalSpace N']
    (g : C(N, N')) {y' : N'} (hg : g ⁻¹' {y'} ⊆ {y})
    (hg' : (ContinuousMap.id M).prodMap g ⁻¹' {(x, y')} ⊆ {(x, y)}) (h : p + q = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ((ContinuousMap.id M).prodMap g) hg' d
        (localHomologyPointCross h a b) =
      localHomologyPointCross h a (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg q b) := by
  have hid : ContinuousMap.id M ⁻¹' {x} ⊆ {x} := subset_rfl
  rw [localHomologyMap_prodMap_localHomologyPointCross (.id M) g hid hg,
    localHomologyMap_eq_id _ rfl hid, ConcreteCategory.id_apply]

/-- **Associativity.** The homeomorphism `(M × N) × P ≃ₜ M × (N × P)` carries `(a × b) × c` to
`a × (b × c)`. -/
theorem localHomologyMap_prodAssoc_localHomologyPointCross {pq qr : ℕ} (hpq : p + q = pq)
    (hd : pq + r = d) (hqr : q + r = qr) (hd' : p + qr = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q)
    (c : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set P) r)
    (h : (Homeomorph.prodAssoc M N P).toContinuousMap ⁻¹' {(x, y, z)} ⊆ {((x, y), z)}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (Homeomorph.prodAssoc M N P).toContinuousMap h
        d (localHomologyPointCross hd (localHomologyPointCross hpq a b) c) =
      localHomologyPointCross hd' a (localHomologyPointCross hqr b c) := by
  subst hpq hqr hd
  obtain ⟨ca, ha⟩ := exists_isLocalCubicalRepresentative {x} a
  obtain ⟨cb, hb⟩ := exists_isLocalCubicalRepresentative {y} b
  obtain ⟨cc, hc⟩ := exists_isLocalCubicalRepresentative {z} c
  simp only [localHomologyPointCross_rfl]
  have := ((ha.localHomologyCrossLeft hb).localHomologyCrossLeft hc).map _ h
  rw [NormalizedCubicalChain.crossProduct_assoc] at this
  exact this.unique ((ha.localHomologyCrossLeft (hb.localHomologyCrossLeft hc)).cast hd')

/-- Associativity, read along the inverse homeomorphism `M × (N × P) ≃ₜ (M × N) × P`. -/
theorem localHomologyMap_prodAssoc_symm_localHomologyPointCross {pq qr : ℕ} (hpq : p + q = pq)
    (hd : pq + r = d) (hqr : q + r = qr) (hd' : p + qr = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q)
    (c : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set P) r)
    (h : (Homeomorph.prodAssoc M N P).symm.toContinuousMap ⁻¹' {((x, y), z)} ⊆ {(x, y, z)}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (Homeomorph.prodAssoc M N P).symm.toContinuousMap h d
        (localHomologyPointCross hd' a (localHomologyPointCross hqr b c)) =
      localHomologyPointCross hd (localHomologyPointCross hpq a b) c := by
  have h' : (Homeomorph.prodAssoc M N P).toContinuousMap ⁻¹' {(x, y, z)} ⊆ {((x, y), z)} :=
    Homeomorph.preimage_singleton_subset_of_apply_eq rfl
  rw [← localHomologyMap_prodAssoc_localHomologyPointCross hpq hd hqr hd' a b c h']
  exact ConcreteCategory.congr_hom (localHomologyMap_comp_localHomologyMap_symm
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (Homeomorph.prodAssoc M N P) h' h d) _

/-- The map `(x, y) ↦ (y, x)` carries only `(x, y)` to `(y, x)`. -/
lemma preimage_prodSwap_singleton (x : M) (y : N) :
    (ContinuousMap.prodSwap : C(M × N, N × M)) ⁻¹' {(y, x)} = {(x, y)} := by
  ext ⟨u, v⟩
  simp [and_comm]

/-- At points, the cross product of the images of absolute classes is the image of the singular
cross product. -/
private lemma localHomologyPointCross_singularHomologyπ (h : p + q = d)
    (a : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) p :
      ModuleCat.{0} ℤ))
    (b : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) q :
      ModuleCat.{0} ℤ)) :
    localHomologyPointCross h
        ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) p a)
        ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) q b) =
      (TopPair.ofSubset ({(x, y)}ᶜ : Set (TopCat.of (M × N)))).singularHomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) d
        ((uliftIntHomologyIso (TopCat.of (M × N)) d).inv
          (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) p q d h
            ((uliftIntHomologyIso (TopCat.of M) p).hom a)
            ((uliftIntHomologyIso (TopCat.of N) q).hom b))) := by
  subst h
  rw [localHomologyPointCross_rfl, localHomologyCrossLeft_apply,
    localHomologyCross_singularHomologyπ_tmul]
  exact singularHomologyπ_localHomologyRestriction_apply (M := M × N)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge (p + q) _

/-- The map of local homology induced by `f` carries the image of an absolute integral class `c` to
the image of `f_* c`. -/
private lemma localHomologyMap_singularHomologyπ_uliftIntHomologyIso_inv (f : C(M, N))
    (hf : f ⁻¹' {y} ⊆ {x})
    (c : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ ℤ) d : ModuleCat.{0} ℤ)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf d
        ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) d ((uliftIntHomologyIso (TopCat.of M) d).inv c)) =
      (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).singularHomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) d ((uliftIntHomologyIso (TopCat.of N) d).inv
          (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) d c)) := by
  have hu := homologyMap_comp_uliftIntHomologyIso_hom (TopCat.ofHom f) d
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at hu
  rw [← ConcreteCategory.comp_apply (SSet.homologyMap _ _ _), ← hu, localHomologyMap_def]
  have hπ := TopPair.singularHomologyπ_naturality
    (TopPair.ofSubsetMap (B := ({x}ᶜ : Set (TopCat.of M))) (B' := ({y}ᶜ : Set (TopCat.of N)))
      (TopCat.ofHom f) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hf)))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) d
  rw [TopPair.ofSubsetMap_fst] at hπ
  exact (ConcreteCategory.congr_hom hπ ((uliftIntHomologyIso (TopCat.of M) d).inv c)).symm

/-- Graded commutativity for the images of absolute classes. -/
private lemma localHomologyMap_prodSwap_singularHomologyπ (h : p + q = d) (h' : q + p = d)
    (a : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) p :
      ModuleCat.{0} ℤ))
    (b : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) q :
      ModuleCat.{0} ℤ)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.prodSwap : C(M × N, N × M))
        (preimage_prodSwap_singleton x y).subset d
        (localHomologyPointCross h
          ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) p a)
          ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) q b)) =
      ((-1 : ℤ) ^ (p * q)) • localHomologyPointCross h'
          ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) q b)
          ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) p a) := by
  rw [localHomologyPointCross_singularHomologyπ, localHomologyPointCross_singularHomologyπ]
  let φ := ((TopPair.ofSubset ({(y, x)}ᶜ : Set (TopCat.of (N × M)))).singularHomologyπ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) d).hom ∘ₗ (uliftIntHomologyIso (TopCat.of (N × M)) d).inv.hom
  refine (localHomologyMap_singularHomologyπ_uliftIntHomologyIso_inv _ _ _).trans
    (Eq.trans ?_ (map_zsmul φ _ _))
  exact congrArg φ (TopCat.singularHomologyMap_prodSwap_singularHomologyCrossBilinear (k := ℤ)
    p q d h ((uliftIntHomologyIso (TopCat.of M) p).hom a)
    ((uliftIntHomologyIso (TopCat.of N) q).hom b))

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A normed space embeds openly in a Hausdorff space so that every local class at the origin, in
the degree of the dimension, becomes the image of an absolute class. -/
private lemma exists_isOpenEmbedding_localHomologyMap_eq_singularHomologyπ (hE : finrank ℝ E = p) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (χ : C(E, Y)), IsOpenEmbedding χ ∧
      ∃ hχ : χ ⁻¹' {χ 0} ⊆ {0}, ∀ w : localHomology (A := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set E) p,
        ∃ b, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) χ hχ p w =
          (TopPair.ofSubset ({χ 0}ᶜ : Set (TopCat.of Y))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) p b := by
  obtain ⟨Y, _, _, χ, hχ, μ, hμ⟩ := exists_isOpenEmbedding_span_singularHomologyπ_uliftInt_eq_top E
  subst hE
  refine ⟨Y, inferInstance, inferInstance, χ, hχ, fun v hv ↦ hχ.injective hv, fun w ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hμ.ge (Submodule.mem_top
    (x := localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) χ
      (T := {χ 0}) (S := {0}) (fun v hv ↦ hχ.injective hv) _ w)))
  exact ⟨c • μ, ((map_zsmul _ c μ).trans ((int_smul_eq_zsmul _ c _).symm.trans hc)).symm⟩

/-- Graded commutativity passes along maps of the two factors. -/
private lemma localHomologyMap_prodSwap_prodMap {M' N' : Type} [TopologicalSpace M']
    [TopologicalSpace N'] (f : C(M, M')) (g : C(N, N')) {x' : M'} {y' : N'}
    (hfg : f.prodMap g ⁻¹' {(x', y')} ⊆ {(x, y)}) (hgf : g.prodMap f ⁻¹' {(y', x')} ⊆ {(y, x)})
    (c : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({(x, y)} : Set (M × N)) d) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.prodSwap : C(M' × N', N' × M'))
        (preimage_prodSwap_singleton x' y').subset d
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMap g) hfg d c) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (g.prodMap f) hgf d
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.prodSwap : C(M × N, N × M)) (preimage_prodSwap_singleton x y).subset d
          c) := by
  have h : ((g.prodMap f).comp ContinuousMap.prodSwap) ⁻¹' {(y', x')} ⊆ {(x, y)} :=
    fun _ hw ↦ (preimage_prodSwap_singleton x y).subset (hgf hw)
  rw [localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) hfg _ h,
    localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) _ hgf h]

/-- **Graded commutativity.** Let `M` and `N` be manifolds of dimensions `p` and `q`. The exchange
of the factors carries the product `a × b` of local classes of degrees `p` and `q` to
`(-1) ^ (p * q)` times `b × a`. -/
theorem localHomologyMap_prodSwap_localHomologyPointCross [T1Space M] [T1Space N]
    [ChartedSpace E M] [ChartedSpace F N] (hE : finrank ℝ E = p) (hF : finrank ℝ F = q)
    (h : p + q = d) (h' : q + p = d)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.prodSwap : C(M × N, N × M))
        (preimage_prodSwap_singleton x y).subset d (localHomologyPointCross h a b) =
      ((-1 : ℤ) ^ (p * q)) • localHomologyPointCross h' b a := by
  -- Read the classes in balls around the points.
  obtain ⟨κ, hκ, hκx⟩ := isOpen_univ.exists_isOpenEmbedding_apply_zero_eq (E := E) (mem_univ x)
  obtain ⟨l, hl, hly⟩ := isOpen_univ.exists_isOpenEmbedding_apply_zero_eq (E := F) (mem_univ y)
  replace hκ := isOpen_univ.isOpenEmbedding_subtypeVal.comp hκ
  replace hl := isOpen_univ.isOpenEmbedding_subtypeVal.comp hl
  let f : C(E, M) := ⟨_, hκ.continuous⟩
  let g : C(F, N) := ⟨_, hl.continuous⟩
  have hf : f ⁻¹' {x} ⊆ {0} := fun v hv ↦ hκ.injective (hv.trans hκx.symm)
  have hg : g ⁻¹' {y} ⊆ {0} := fun v hv ↦ hl.injective (hv.trans hly.symm)
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) f hκ
    hκx hf p
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) g hl
    hly hg q
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf p)).2 a
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg q)).2 b
  have hfg : f.prodMap g ⁻¹' {(x, y)} ⊆ {(0, 0)} :=
    fun w hw ↦ Prod.ext (hf (congrArg Prod.fst hw)) (hg (congrArg Prod.snd hw))
  have hgf : g.prodMap f ⁻¹' {(y, x)} ⊆ {(0, 0)} :=
    fun w hw ↦ Prod.ext (hg (congrArg Prod.fst hw)) (hf (congrArg Prod.snd hw))
  rw [← localHomologyMap_prodMap_localHomologyPointCross f g hf hg hfg,
    ← localHomologyMap_prodMap_localHomologyPointCross g f hg hf hgf,
    localHomologyMap_prodSwap_prodMap f g hfg hgf, ← map_zsmul]
  refine congrArg _ ?_
  -- Embed the balls in spaces where the classes come from absolute ones.
  obtain ⟨Y, _, _, χ, hχ, hχ₀, ha⟩ :=
    exists_isOpenEmbedding_localHomologyMap_eq_singularHomologyπ hE
  obtain ⟨Z, _, _, ψ, hψ, hψ₀, hb⟩ :=
    exists_isOpenEmbedding_localHomologyMap_eq_singularHomologyπ hF
  obtain ⟨a', ha'⟩ := ha a
  obtain ⟨b', hb'⟩ := hb b
  have hχψ : χ.prodMap ψ ⁻¹' {(χ 0, ψ 0)} ⊆ {(0, 0)} :=
    fun w hw ↦ Prod.ext (hχ₀ (congrArg Prod.fst hw)) (hψ₀ (congrArg Prod.snd hw))
  have hψχ : ψ.prodMap χ ⁻¹' {(ψ 0, χ 0)} ⊆ {(0, 0)} :=
    fun w hw ↦ Prod.ext (hψ₀ (congrArg Prod.fst hw)) (hχ₀ (congrArg Prod.snd hw))
  have : IsIso (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ψ.prodMap χ) hψχ d) :=
    isIso_localHomologyMap_singleton_of_isOpenEmbedding _ _ (hψ.prodMap hχ) rfl hψχ d
  apply (ConcreteCategory.bijective_of_isIso
    (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ψ.prodMap χ) hψχ d)).1
  rw [← localHomologyMap_prodSwap_prodMap χ ψ hχψ hψχ, map_zsmul,
    localHomologyMap_prodMap_localHomologyPointCross χ ψ hχ₀ hψ₀ hχψ,
    localHomologyMap_prodMap_localHomologyPointCross ψ χ hψ₀ hχ₀ hψχ, ha', hb']
  exact localHomologyMap_prodSwap_singularHomologyπ h h' a' b'

/-- **A product with a local orientation on the left determines the other factor.** -/
theorem IsLocalOrientation.localHomologyPointCross_right_injective [T1Space M]
    [T1Space N] [ChartedSpace E M] [ChartedSpace F N] (hE : finrank ℝ E = p) (h : p + q = d)
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p}
    (ha : IsLocalOrientation x p a) :
    Function.Injective (localHomologyPointCross (y := y) (q := q) h a) := by
  subst h
  intro b b' hb
  rw [localHomologyPointCross_rfl, localHomologyPointCross_rfl] at hb
  exact (bijective_localHomologyCrossLeft x hE ha (chartAt F y) (mem_chart_source F y) q).1 hb

/-- **A product with a local orientation on the right determines the other factor.** -/
theorem IsLocalOrientation.localHomologyPointCross_left_injective [T1Space M]
    [T1Space N] [ChartedSpace E M] [ChartedSpace F N] (hE : finrank ℝ E = p)
    (hF : finrank ℝ F = q) (h : p + q = d)
    {b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q}
    (hb : IsLocalOrientation y q b) :
    Function.Injective fun a : localHomology (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p ↦ localHomologyPointCross h a b := by
  intro a a' haa'
  have h' : q + p = d := (Nat.add_comm q p).trans h
  have key := congrArg (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ContinuousMap.prodSwap : C(M × N, N × M)) (preimage_prodSwap_singleton x y).subset d) haa'
  simp only [localHomologyMap_prodSwap_localHomologyPointCross hE hF h h'] at key
  have hs : ((-1 : ℤ) ^ (p * q)) * (-1) ^ (p * q) = 1 := by
    rw [← mul_pow]; simp
  have key' := congrArg (((-1 : ℤ) ^ (p * q)) • ·) key
  simp only [smul_smul, hs, one_smul] at key'
  exact hb.localHomologyPointCross_right_injective (E := F) (F := E) hF h' key'

end TauCeti
