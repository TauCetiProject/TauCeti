/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.AlgebraicGeometry.Fibers.Composition
public import TauCeti.RingTheory.AdicCompletion.FirstOrderSurjective
import TauCeti.AlgebraicGeometry.Fibers.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.RingTheory.AdicCompletion.RingHom

/-!
# Formal immersions

A morphism of schemes `f : X ⟶ Y` is a *formal immersion at a point `x`* of `X` if the induced
homomorphism of completed local rings `Ô_{Y, f x} → Ô_{X, x}` is surjective. This file proves the
first-order criteria for formal immersions and their rigidity property.

* *Cotangent criterion.* `f` is a formal immersion at `x` if and only if `κ(f x) → κ(x)` is an
  isomorphism and the cotangent map `𝔪_{f x} / 𝔪_{f x} ^ 2 → 𝔪_x / 𝔪_x ^ 2` is surjective.
* *Fibre criterion.* For `f : X ⟶ Y` over a scheme `S`, being a formal immersion at `x` can be
  tested on the map of fibres `X_s ⟶ Y_s` over the image `s` of `x`.
* *Rigidity.* Let `R` be a Noetherian local ring, or more generally a local ring separated for its
  maximal ideal. Two morphisms `Spec R ⟶ X` which send the closed point to a point `x` at which `f`
  is a formal immersion are equal as soon as their composites with `f` are. So `f` is injective on
  the `R`-points of `X` in the residue class of a given point over the residue field of `R`.

Rigidity turns a linear condition on the special fibre into injectivity on rational points. Let `X`
and `Y` be proper over `ℤ_(ℓ)`, so that their rational points extend to sections over `ℤ_(ℓ)`, and
let `f` be a formal immersion at a point `x` of `X` over `𝔽_ℓ`. Two rational points of `X` which
both reduce to `x` and have the same image in `Y` are equal. This is the last step of Mazur's
method for bounding the rational points of modular curves and of their symmetric powers.

The definition is usually given for locally Noetherian schemes. None of the results here needs this
hypothesis, except that `𝔪_x` has to be finitely generated in the variant
`AlgebraicGeometry.Scheme.Hom.isFormalImmersionAt_iff_map_maximalIdeal_eq` of the cotangent
criterion.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsFormalImmersionAt`: `f` is a formal immersion at `x`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isFormalImmersionAt_iff`: the cotangent criterion.
* `AlgebraicGeometry.Scheme.Hom.isFormalImmersionAt_fiberCompMap_iff`: the fibre criterion.
* `AlgebraicGeometry.Scheme.Hom.isFormalImmersionAt_of_surjectiveOnStalks`: closed immersions,
  and all immersions, are formal immersions at every point.
* `AlgebraicGeometry.Scheme.Hom.isFormalImmersionAt_specMap_of_forall_exists_sub_mem_sq`: a
  sufficient condition for affine schemes.
* `AlgebraicGeometry.Scheme.Hom.IsFormalImmersionAt.comp` and
  `AlgebraicGeometry.Scheme.Hom.IsFormalImmersionAt.of_comp`: composites and first factors.
* `AlgebraicGeometry.Scheme.Hom.isFormalImmersionAt_iff_isIso_residueFieldMap`: an étale morphism,
  or any formally unramified one, is a formal immersion exactly at the points without residue field
  extension.
* `AlgebraicGeometry.Scheme.Hom.IsFormalImmersionAt.hom_ext` and
  `AlgebraicGeometry.Scheme.Hom.IsFormalImmersionAt.injOn_residueClass`: rigidity.

## References

* M. Derickx, S. Kamienny, W. Stein, M. Stoll, *Torsion points on elliptic curves over number
  fields of small degree*, [arXiv:1707.00364](https://arxiv.org/abs/1707.00364), Definition 4.1 and
  Lemma 4.2.
* P. Parent, *Bornes effectives pour la torsion des courbes elliptiques sur les corps de nombres*,
  [arXiv:alg-geom/9611022](https://arxiv.org/abs/alg-geom/9611022), Lemme 4.13.
* M. Rebolledo, *Merel's theorem on the boundedness of the torsion of elliptic curves*, in
  Arithmetic Geometry, Clay Mathematics Proceedings 8, 2009, §2.2.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z S : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ Y` is a *formal immersion at a point `x`* of `X` if the induced
homomorphism of completed local rings `Ô_{Y, f x} → Ô_{X, x}` is surjective. The completions are
taken at the maximal ideals. -/
def IsFormalImmersionAt (f : X ⟶ Y) (x : X) : Prop :=
  Function.Surjective <| AdicCompletion.mapₐ (f.stalkMap x).hom.toIntAlgHom
    (maximalIdeal_comap (f.stalkMap x).hom).ge

/-- The definition of a formal immersion at a point, by completed local rings. -/
theorem isFormalImmersionAt_iff_surjective_mapₐ (f : X ⟶ Y) (x : X) :
    f.IsFormalImmersionAt x ↔
      Function.Surjective (AdicCompletion.mapₐ (f.stalkMap x).hom.toIntAlgHom
        (maximalIdeal_comap (f.stalkMap x).hom).ge) :=
  Iff.rfl

/-- **Formal immersions are detected to first order.** A morphism `f` is a formal immersion at `x`
if and only if every germ at `x` is congruent modulo `𝔪_x ^ 2` to the pullback of a germ at
`f x`. -/
theorem isFormalImmersionAt_iff_forall_exists_sub_mem_sq (f : X ⟶ Y) (x : X) :
    f.IsFormalImmersionAt x ↔
      ∀ b, ∃ a, b - (f.stalkMap x).hom a ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 :=
  AdicCompletion.mapₐ_surjective_iff_forall_exists_sub_mem_sq (f.stalkMap x).hom.toIntAlgHom _
    (maximalIdeal_comap (f.stalkMap x).hom).le

/-- **The cotangent criterion.** A morphism `f : X ⟶ Y` is a formal immersion at `x` if and only if
`κ(f x) → κ(x)` is an isomorphism and the cotangent map
`𝔪_{f x} / 𝔪_{f x} ^ 2 → 𝔪_x / 𝔪_x ^ 2` is surjective. -/
theorem isFormalImmersionAt_iff (f : X ⟶ Y) (x : X) :
    f.IsFormalImmersionAt x ↔ IsIso (f.residueFieldMap x) ∧
      Function.Surjective (cotangentSpaceMap (f.stalkMap x).hom) := by
  rw [isFormalImmersionAt_iff_forall_exists_sub_mem_sq, forall_exists_sub_mem_sq_iff,
    isIso_residueFieldMap_iff_surjective_map]

/-- If the maximal ideal of `𝒪_{X, x}` is finitely generated, for instance if `X` is locally
Noetherian, then `f : X ⟶ Y` is a formal immersion at `x` if and only if `κ(f x) → κ(x)` is an
isomorphism and `𝔪_{f x}` generates `𝔪_x`. -/
theorem isFormalImmersionAt_iff_map_maximalIdeal_eq (f : X ⟶ Y) (x : X)
    (hx : (maximalIdeal (X.presheaf.stalk x)).FG) :
    f.IsFormalImmersionAt x ↔ IsIso (f.residueFieldMap x) ∧
      (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
        maximalIdeal (X.presheaf.stalk x) := by
  rw [isFormalImmersionAt_iff_forall_exists_sub_mem_sq,
    forall_exists_sub_mem_sq_iff_map_maximalIdeal_eq hx, isIso_residueFieldMap_iff_surjective_map]

/-- A formal immersion at `x` induces an isomorphism of the residue fields at `x`. -/
theorem IsFormalImmersionAt.isIso_residueFieldMap {f : X ⟶ Y} {x : X}
    (h : f.IsFormalImmersionAt x) : IsIso (f.residueFieldMap x) :=
  ((isFormalImmersionAt_iff f x).mp h).1

/-- A formal immersion at `x` is surjective on cotangent spaces at `x`. -/
theorem IsFormalImmersionAt.cotangentSpaceMap_surjective {f : X ⟶ Y} {x : X}
    (h : f.IsFormalImmersionAt x) :
    Function.Surjective (cotangentSpaceMap (f.stalkMap x).hom) :=
  ((isFormalImmersionAt_iff f x).mp h).2

/-- A morphism is a formal immersion at every point at which its map of local rings is
surjective. -/
theorem isFormalImmersionAt_of_surjective_stalkMap {f : X ⟶ Y} {x : X}
    (h : Function.Surjective (f.stalkMap x)) : f.IsFormalImmersionAt x := by
  rw [isFormalImmersionAt_iff_forall_exists_sub_mem_sq]
  exact fun b ↦ (h b).imp fun a ha ↦ by simp [← ha]

/-- A morphism which is surjective on local rings, for instance a closed immersion, an open
immersion or any other immersion, is a formal immersion at every point. -/
theorem isFormalImmersionAt_of_surjectiveOnStalks (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) :
    f.IsFormalImmersionAt x :=
  isFormalImmersionAt_of_surjective_stalkMap (f.stalkMap_surjective x)

/-- **Affine criterion.** Let `φ : A ⟶ B` be a homomorphism of rings and `𝔭` a prime ideal of `B`.
If `φ` is surjective modulo `𝔭 ^ 2`, then `Spec B ⟶ Spec A` is a formal immersion at `𝔭`. The
converse fails: if `A` is a discrete valuation ring with fraction field `B`, the open immersion
`Spec B ⟶ Spec A` is a formal immersion at the zero ideal. -/
theorem isFormalImmersionAt_specMap_of_forall_exists_sub_mem_sq {A B : CommRingCat.{u}}
    (φ : A ⟶ B) (x : Spec B) (h : ∀ b, ∃ a, b - φ.hom a ∈ x.asIdeal ^ 2) :
    (Spec.map φ).IsFormalImmersionAt x := by
  rw [isFormalImmersionAt_iff_forall_exists_sub_mem_sq]
  have := x.isPrime
  let : Algebra B ((Spec B).presheaf.stalk x) := StructureSheaf.stalkAlgebra B x
  have : IsLocalization.AtPrime ((Spec B).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk B x
  let ι := algebraMap B ((Spec B).presheaf.stalk x)
  -- The germs at the image of `x` given by elements of `A`, and their pullbacks.
  let α : A → (Spec A).presheaf.stalk (Spec.map φ x) := StructureSheaf.toStalk A (Spec.map φ x)
  have hstalk (a : A) : ((Spec.map φ).stalkMap x).hom (α a) = ι (φ.hom a) :=
    congr(($(stalkMap_toStalk φ x)).hom a)
  have hι {c : B} (hc : c ∈ x.asIdeal ^ 2) :
      ι c ∈ maximalIdeal ((Spec B).presheaf.stalk x) ^ 2 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hc
  intro b
  -- Write the germ `b` as a fraction `c / s` and approximate `c` and `s` by `φ a` and `φ t`.
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj x.asIdeal.primeCompl b
  obtain ⟨a, ha⟩ := h c
  obtain ⟨t, ht⟩ := h s
  have htx : φ.hom t ∈ x.asIdeal.primeCompl := fun hmem ↦
    s.property (by simpa using add_mem (Ideal.pow_le_self two_ne_zero ht) hmem)
  have hunit : IsUnit (ι (φ.hom t)) := IsLocalization.map_units _ (⟨_, htx⟩ : x.asIdeal.primeCompl)
  obtain ⟨u, hu⟩ := isUnit_of_map_unit ((Spec.map φ).stalkMap x).hom (α t) (hstalk t ▸ hunit)
  refine ⟨α a * ↑u⁻¹, ?_⟩
  rw [← Ideal.mul_unit_mem_iff_mem _ hunit]
  have hsplit : (b - ((Spec.map φ).stalkMap x).hom (α a * ↑u⁻¹)) * ι (φ.hom t) =
      ι (c - φ.hom a) - b * ι (s - φ.hom t) := by
    rw [sub_mul, ← hstalk t, ← map_mul, mul_assoc, ← hu, Units.inv_mul, mul_one, hu, hstalk, hstalk,
      map_sub, map_sub, mul_sub, hcs]
    ring
  exact hsplit ▸ sub_mem (hι ha) (Ideal.mul_mem_left _ _ (hι ht))

/-- The composite of a formal immersion at `x` and a formal immersion at the image of `x` is a
formal immersion at `x`. -/
theorem IsFormalImmersionAt.comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : X} (hf : f.IsFormalImmersionAt x)
    (hg : g.IsFormalImmersionAt (f x)) : (f ≫ g).IsFormalImmersionAt x := by
  rw [isFormalImmersionAt_iff_forall_exists_sub_mem_sq] at *
  intro b
  obtain ⟨a, ha⟩ := hf b
  obtain ⟨c, hc⟩ := hg a
  have hsplit : b - ((f ≫ g).stalkMap x).hom c = b - (f.stalkMap x).hom a +
      (f.stalkMap x).hom (a - (g.stalkMap (f x)).hom c) := by
    rw [map_sub, sub_add_sub_cancel]
    exact congr(b - ($(stalkMap_comp f g x)).hom c)
  have hmap : (maximalIdeal (Y.presheaf.stalk (f x)) ^ 2).map (f.stalkMap x).hom ≤
      maximalIdeal (X.presheaf.stalk x) ^ 2 := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (map_maximalIdeal_le _) 2
  exact ⟨c, hsplit ▸ add_mem ha (hmap (Ideal.mem_map_of_mem _ hc))⟩

/-- If `f ≫ g` is a formal immersion at `x`, then so is `f`. -/
theorem IsFormalImmersionAt.of_comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : X}
    (h : (f ≫ g).IsFormalImmersionAt x) : f.IsFormalImmersionAt x := by
  rw [isFormalImmersionAt_iff_forall_exists_sub_mem_sq] at *
  intro b
  obtain ⟨c, hc⟩ := h b
  have hfg : ((f ≫ g).stalkMap x).hom c = (f.stalkMap x).hom ((g.stalkMap (f x)).hom c) :=
    congr(($(stalkMap_comp f g x)).hom c)
  exact ⟨(g.stalkMap (f x)).hom c, hfg ▸ hc⟩

/-- **Étale morphisms.** A formally unramified morphism `f`, for instance an étale one, is a formal
immersion at `x` if and only if `κ(f x) → κ(x)` is an isomorphism. -/
theorem isFormalImmersionAt_iff_isIso_residueFieldMap (f : X ⟶ Y) [FormallyUnramified f] (x : X) :
    f.IsFormalImmersionAt x ↔ IsIso (f.residueFieldMap x) := by
  refine ⟨fun h ↦ h.isIso_residueFieldMap, fun h ↦ ?_⟩
  rw [isFormalImmersionAt_iff_forall_exists_sub_mem_sq]
  let := (f.stalkMap x).hom.toAlgebra
  have := f.isLocalHom_stalkMap_toAlgebra x
  have := f.formallyUnramified_stalkMap_toAlgebra x
  exact exists_sub_mem_sq_of_formallyUnramified
    ((isIso_residueFieldMap_iff_surjective_map f x).mp h)

/-- **The fibre criterion.** Let `f : X ⟶ Y` be a morphism over `S`, where `Y` is an `S`-scheme by
`g`, and let `z` be a point of the fibre `X_s` of `X` over a point `s` of `S`. The map of fibres
`f_s : X_s ⟶ Y_s` is a formal immersion at `z` if and only if `f` is a formal immersion at the
image of `z` in `X`. -/
@[simp]
theorem isFormalImmersionAt_fiberCompMap_iff (f : X ⟶ Y) (g : Y ⟶ S) (s : S)
    (z : (f ≫ g).fiber s) :
    (fiberCompMap f g s).IsFormalImmersionAt z ↔
      f.IsFormalImmersionAt ((f ≫ g).fiberι s z) := by
  rw [isFormalImmersionAt_iff_forall_exists_sub_mem_sq,
    isFormalImmersionAt_iff_forall_exists_sub_mem_sq]
  have hw : g.fiberι s (fiberCompMap f g s z) = f ((f ≫ g).fiberι s z) := by
    rw [← Scheme.Hom.comp_apply, fiberCompMap_fiberι, Scheme.Hom.comp_apply]
  let p : Y.presheaf.stalk (f ((f ≫ g).fiberι s z)) ⟶
      (g.fiber s).presheaf.stalk (fiberCompMap f g s z) :=
    (Y.presheaf.stalkCongr (.of_eq hw.symm)).hom ≫ (g.fiberι s).stalkMap _
  have hq := ((f ≫ g).fiberι s).stalkMap_surjective z
  rw [← map_maximalIdeal_of_surjective (((f ≫ g).fiberι s).stalkMap z).hom hq]
  refine (Ideal.forall_exists_sub_mem_sq_iff_of_ker_le (p := p.hom) ?_ hq ?_ ?_).symm
  · rw [CommRingCat.hom_comp, RingHom.coe_comp]
    exact ((g.fiberι s).stalkMap_surjective _).comp (ConcreteCategory.bijective_of_isIso _).2
  · rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_congr_hom _ _ (fiberCompMap_fiberι f g s).symm z,
      Scheme.Hom.stalkMap_comp, Category.assoc]
    -- The two sides differ only in the spelling of the point `f w` as the image under `f` of `w`
    -- and as its image under the composite `(f ≫ g).fiberι s ≫ f`, which are equal by definition.
    rfl
  · rw [ker_stalkMap_fiberι, map_maximalIdeal_stalkMap_comp,
      maximalIdeal_comap]
    exact Ideal.map_mono (map_maximalIdeal_le _)

/-- **The fibre criterion**, at a point `x` of `X`: the morphism `f : X ⟶ Y` over `S` is a formal
immersion at `x` if and only if the map of fibres over the image of `x` in `S` is one at the point
of the fibre given by `x`. -/
theorem isFormalImmersionAt_iff_fiberCompMap_asFiber (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    f.IsFormalImmersionAt x ↔
      (fiberCompMap f g ((f ≫ g) x)).IsFormalImmersionAt ((f ≫ g).asFiber x) := by
  rw [isFormalImmersionAt_fiberCompMap_iff, fiberι_asFiber]

/-- **Rigidity of formal immersions.** Let `f : X ⟶ Y` be a formal immersion at `x`, and let `R` be
a local ring separated for its maximal ideal, for instance a Noetherian one. Two morphisms
`s₁ s₂ : Spec R ⟶ X` which send the closed point to `x` are equal if `s₁ ≫ f = s₂ ≫ f`. -/
theorem IsFormalImmersionAt.hom_ext {f : X ⟶ Y} {x : X} (hf : f.IsFormalImmersionAt x)
    {R : Type u} [CommRing R] [IsLocalRing R] [IsHausdorff (maximalIdeal R) R]
    {s₁ s₂ : Spec (.of R) ⟶ X}
    (h₁ : s₁ (closedPoint R) = x) (h₂ : s₂ (closedPoint R) = x) (h : s₁ ≫ f = s₂ ≫ f) :
    s₁ = s₂ := by
  -- Both morphisms factor through `Spec 𝒪_{X, x}`, by local homomorphisms `φ₁` and `φ₂`.
  obtain ⟨⟨x₁, φ₁, hφ₁⟩, rfl⟩ := (SpecToEquivOfLocalRing X (.of R)).symm.surjective s₁
  obtain ⟨⟨x₂, φ₂, hφ₂⟩, rfl⟩ := (SpecToEquivOfLocalRing X (.of R)).symm.surjective s₂
  obtain rfl : x₁ = x := by
    rw [← h₁]
    exact congr(($((SpecToEquivOfLocalRing X (.of R)).apply_symm_apply ⟨x₁, φ₁, hφ₁⟩)).1).symm
  obtain rfl : x₂ = x₁ := by
    rw [← h₂]
    exact congr(($((SpecToEquivOfLocalRing X (.of R)).apply_symm_apply ⟨x₂, φ₂, hφ₂⟩)).1).symm
  -- They agree on the image of `𝒪_{Y, f x}`, which is dense.
  have hcomp : f.stalkMap x₂ ≫ φ₁ = f.stalkMap x₂ ≫ φ₂ := by
    refine Spec.map_injective ((cancel_mono (Y.fromSpecStalk (f x₂))).mp ?_)
    simpa [SpecToEquivOfLocalRing] using h
  have hφ : φ₁ = φ₂ := by
    ext1
    refine IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow (ι := (f.stalkMap x₂).hom)
      (I := maximalIdeal (X.presheaf.stalk x₂)) (J := maximalIdeal R)
      (Ideal.exists_sub_mem_pow_of_sq
        ((isFormalImmersionAt_iff_forall_exists_sub_mem_sq f x₂).mp hf))
      (maximalIdeal_comap φ₁.hom).ge (maximalIdeal_comap φ₂.hom).ge ?_
    simpa using congr(($hcomp).hom)
  subst hφ
  rfl

/-- **Rigidity on residue classes.** Let `R` be a local ring separated for its maximal ideal, for
instance `ℤ_(ℓ)`, with residue field `k`, and let `x : Spec k ⟶ X` be a `k`-point at which
`f : X ⟶ Y` is a formal immersion. Then composition with `f` is injective on the morphisms
`Spec R ⟶ X` which reduce to `x`. -/
theorem IsFormalImmersionAt.injOn_residueClass {f : X ⟶ Y} {R : Type u} [CommRing R]
    [IsLocalRing R] [IsHausdorff (maximalIdeal R) R] {x : Spec (.of (ResidueField R)) ⟶ X}
    (hf : f.IsFormalImmersionAt (x (closedPoint (ResidueField R)))) :
    Set.InjOn (· ≫ f)
      {s : Spec (.of R) ⟶ X | Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ s = x} := by
  have : IsLocalHom (CommRingCat.ofHom (IsLocalRing.residue R)).hom :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue R))
  have key (s : Spec (.of R) ⟶ X)
      (hs : Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ s = x) :
      s (closedPoint R) = x (closedPoint (ResidueField R)) := by
    subst hs
    -- `closedPoint` is a point of a prime spectrum, so `Scheme.Hom.comp_apply` is used as a term.
    exact ((Scheme.Hom.comp_apply _ s _).trans (congrArg s Spec_closedPoint)).symm
  exact fun s₁ h₁ s₂ h₂ h ↦ hf.hom_ext (key s₁ h₁) (key s₂ h₂) h

end AlgebraicGeometry.Scheme.Hom
