/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.Homology.DieudonneComplex.Saturated

/-!
# The normalized décalage of a Dieudonné complex

For a `p`-torsion-free Dieudonné complex `M` the normalized décalage `E_p(M)`, with terms
`{x ∈ Mⁿ | d x ∈ p Mⁿ⁺¹}` and differential `d / p`, is again a `p`-torsion-free Dieudonné
complex: the Frobenius of `M` preserves `E_p(M)`. The Frobenius is moreover a morphism of
Dieudonné complexes `α_F : M ⟶ E_p(M)`, natural in `M`, and `α_F` for `E_p(M)` is `E_p(α_F)`.

A `p`-torsion-free Dieudonné complex is saturated iff `α_F : M ⟶ E_p(M)` is an isomorphism, and
every morphism from `M` to a saturated Dieudonné complex extends uniquely along `α_F`. Iterating
`E_p` therefore produces the saturation of `M`.

## Main definitions

* `TauCeti.DieudonneComplex.decalage`: the Dieudonné complex `E_p(M)`.
* `TauCeti.DieudonneComplex.toDecalage`: the morphism `α_F : M ⟶ E_p(M)`.
* `TauCeti.DieudonneComplex.decalageMap`: the morphism `E_p(M) ⟶ E_p(N)` induced by `M ⟶ N`.
* `TauCeti.DieudonneComplex.IsSaturated.decalageDesc`: the extension along `α_F` of a morphism to
  a saturated Dieudonné complex.

## Main results

* `TauCeti.DieudonneComplex.toDecalage_naturality`: `α_F` is natural.
* `TauCeti.DieudonneComplex.decalageMap_toDecalage`: `E_p(α_F) = α_F`.
* `TauCeti.DieudonneComplex.isSaturated_iff_isIso_toDecalage`: saturation means that `α_F` is an
  isomorphism of Dieudonné complexes.
* `TauCeti.DieudonneComplex.IsSaturated.toDecalage_comp_decalageDesc`,
  `TauCeti.DieudonneComplex.decalage_hom_ext`: existence and uniqueness of extensions.

## References

* B. Bhatt, J. Lurie, A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque 424 (2021),
  arXiv:1805.05501, Remark 2.1.4 and Proposition 2.3.1.
-/

public section

open CategoryTheory CochainComplex

universe u

namespace TauCeti

namespace DieudonneComplex

variable {p : ℕ} {M N K : DieudonneComplex.{u} p}
  (hM : ∀ n, IsSMulRegular (M.X n) p) (hN : ∀ n, IsSMulRegular (N.X n) p)

variable (M) in
/-- The normalized décalage `E_p(M)` of a `p`-torsion-free Dieudonné complex `M`, with the
Frobenius of `M`. -/
@[expose, simps toCochainComplex]
noncomputable def decalage : DieudonneComplex.{u} p where
  toCochainComplex := normalizedDecalage M.toCochainComplex p hM
  F n := AddCommGrpCat.ofHom ((decalageAddSubgroup M.toCochainComplex p n).subtype) ≫
    (M.toNormalizedDecalage hM).f n
  d_F n x := by
    -- `d_E (F x) = F (d x) = F (p • d_E x)`, since `α_F` is a cochain map.
    refine (ConcreteCategory.congr_hom ((M.toNormalizedDecalage hM).comm n (n + 1)) x.val).trans ?_
    refine (congrArg ((M.toNormalizedDecalage hM).f (n + 1)).hom
      (smul_normalizedDecalage_d hM n (n + 1) x).symm).trans ?_
    exact map_nsmul _ _ _

/-- The Frobenius of `E_p(M)` is the restriction of the Frobenius of `M`. -/
@[simp]
lemma decalage_F_apply {n : ℤ} (x : (M.decalage hM).X n) :
    Subtype.val (((M.decalage hM).F n).hom x) = (M.F n).hom x.val :=
  toNormalizedDecalage_f_apply M hM n x.val

/-- The normalized décalage of a `p`-torsion-free Dieudonné complex is `p`-torsion-free. -/
lemma isSMulRegular_decalage (n : ℤ) : IsSMulRegular ((M.decalage hM).X n) p := fun _ _ h ↦
  Subtype.ext (hM n (congrArg Subtype.val h))

variable (M) in
/-- The Frobenius of a `p`-torsion-free Dieudonné complex `M` as a morphism of Dieudonné complexes
`α_F : M ⟶ E_p(M)`. -/
noncomputable def toDecalage : M ⟶ M.decalage hM where
  hom := M.toNormalizedDecalage hM
  comm_F _ := by
    ext x
    refine congrArg ((M.toNormalizedDecalage hM).f _).hom ?_
    exact (toNormalizedDecalage_f_apply M hM _ x).symm

@[simp]
lemma toDecalage_hom : (M.toDecalage hM).hom = M.toNormalizedDecalage hM :=
  (rfl)

/-- The underlying element of `α_F x` is `F x`. -/
lemma toDecalage_f_apply {n : ℤ} (x : M.X n) :
    Subtype.val (((M.toDecalage hM).hom.f n).hom x) = (M.F n).hom x :=
  toNormalizedDecalage_f_apply M hM n x

/-- The value of `α_F` at an element of `E_p(M)` is its Frobenius in `E_p(M)`. -/
lemma toDecalage_f_val {n : ℤ} (x : (M.decalage hM).X n) :
    ((M.toDecalage hM).hom.f n).hom x.val = ((M.decalage hM).F n).hom x :=
  Subtype.ext ((toDecalage_f_apply hM x.val).trans (decalage_F_apply hM x).symm)

/-- The morphism `E_p(M) ⟶ E_p(N)` induced by a morphism `f : M ⟶ N` of `p`-torsion-free
Dieudonné complexes: it is `f` on elements. -/
noncomputable def decalageMap (f : M ⟶ N) : M.decalage hM ⟶ N.decalage hN where
  hom := normalizedDecalageMap hM hN f.hom
  comm_F n := by
    ext x
    refine Subtype.ext ?_
    refine (normalizedDecalageMap_f_apply hM hN f.hom n _).trans ?_
    refine Eq.trans ?_ (decalage_F_apply hN _).symm
    refine (congrArg (f.hom.f n).hom (decalage_F_apply hM x)).trans ?_
    refine (f.comm_F_apply n x.val).trans (congrArg (N.F n).hom ?_)
    exact (normalizedDecalageMap_f_apply hM hN f.hom n x).symm

@[simp]
lemma decalageMap_hom (f : M ⟶ N) :
    (decalageMap hM hN f).hom = normalizedDecalageMap hM hN f.hom :=
  (rfl)

@[simp]
lemma decalageMap_id : decalageMap hM hM (𝟙 M) = 𝟙 _ :=
  hom_ext (normalizedDecalageMap_id hM)

@[simp]
lemma decalageMap_comp (hK : ∀ n, IsSMulRegular (K.X n) p) (f : M ⟶ N) (g : N ⟶ K) :
    decalageMap hM hK (f ≫ g) = decalageMap hM hN f ≫ decalageMap hN hK g :=
  hom_ext (normalizedDecalageMap_comp hM hN hK f.hom g.hom)

/-- `α_F` is natural in morphisms of `p`-torsion-free Dieudonné complexes. -/
@[reassoc]
lemma toDecalage_naturality (f : M ⟶ N) :
    M.toDecalage hM ≫ decalageMap hM hN f = f ≫ N.toDecalage hN :=
  hom_ext (toNormalizedDecalage_naturality M hM hN f)

/-- The morphism `E_p(α_F) : E_p(M) ⟶ E_p(E_p(M))` is `α_F` for `E_p(M)`. -/
lemma decalageMap_toDecalage :
    decalageMap hM (isSMulRegular_decalage hM) (M.toDecalage hM) =
      (M.decalage hM).toDecalage (isSMulRegular_decalage hM) := by
  ext n x
  refine Subtype.ext ?_
  refine (normalizedDecalageMap_f_apply hM _ _ n x).trans ?_
  exact (toDecalage_f_val hM x).trans (toDecalage_f_apply _ x).symm

/-- A `p`-torsion-free Dieudonné complex is saturated iff `α_F : M ⟶ E_p(M)` is an isomorphism of
Dieudonné complexes. -/
lemma isSaturated_iff_isIso_toDecalage : M.IsSaturated ↔ IsIso (M.toDecalage hM) :=
  (isSaturated_iff_isIso_toNormalizedDecalage hM).trans
    (isIso_iff_of_reflects_iso (M.toDecalage hM) (forget p))

/-- Morphisms from `E_p(M)` to a Dieudonné complex with injective Frobenius, for instance a
saturated one, are determined by their composites with `α_F : M ⟶ E_p(M)`. -/
lemma decalage_hom_ext (hK : ∀ n, Function.Injective (K.F n).hom) {g g' : M.decalage hM ⟶ K}
    (h : M.toDecalage hM ≫ g = M.toDecalage hM ≫ g') : g = g' := by
  ext n x
  refine hK n ?_
  -- `F (g x) = g (F x) = g (α_F x)`.
  have hg (g : M.decalage hM ⟶ K) :
      (K.F n).hom ((g.hom.f n).hom x) = ((M.toDecalage hM ≫ g).hom.f n).hom x.val :=
    (g.comm_F_apply n x).symm.trans (congrArg (g.hom.f n).hom (toDecalage_f_val hM x).symm)
  exact (hg g).trans ((congrArg (fun f ↦ (f.hom.f n).hom x.val) h).trans (hg g').symm)

namespace IsSaturated

variable (hK : K.IsSaturated) (f : M ⟶ K)

/-- The extension `E_p(M) ⟶ K` along `α_F : M ⟶ E_p(M)` of a morphism `f : M ⟶ K` to a saturated
Dieudonné complex: the composite of `E_p(f)` and the inverse of `α_F` for `K`. -/
noncomputable def decalageDesc : M.decalage hM ⟶ K :=
  haveI := (isSaturated_iff_isIso_toDecalage hK.isSMulRegular).1 hK
  decalageMap hM hK.isSMulRegular f ≫ inv (K.toDecalage hK.isSMulRegular)

@[reassoc (attr := simp)]
lemma toDecalage_comp_decalageDesc : M.toDecalage hM ≫ hK.decalageDesc hM f = f := by
  have := (isSaturated_iff_isIso_toDecalage hK.isSMulRegular).1 hK
  rw [decalageDesc, toDecalage_naturality_assoc, IsIso.hom_inv_id, Category.comp_id]

end IsSaturated

end DieudonneComplex

end TauCeti
