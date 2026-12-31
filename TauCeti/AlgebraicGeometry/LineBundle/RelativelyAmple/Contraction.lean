/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.Descent.Contraction.Basic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# Contractions and relatively ample classes

Let `c : X ⟶ Q` be a surjective morphism of schemes over `S` with `c_* 𝒪_X = 𝒪_Q`, for instance a
contraction. A morphism `h : X ⟶ Z` over `S` factors through `c`, uniquely, if there is a class `b`
on `Z`, relatively ample over `S`, such that a positive power of `h^* b` is pulled back from `Q`.
For `Z` is covered by affine opens whose preimages in `X` are nonvanishing loci of sections of
powers of `h^* b` (`LineBundleClass.IsRelativelyAmple.exists_preimage_eq_nonvanishingLocus`), and
these are preimages of opens of `Q`
(`AlgebraicGeometry.Scheme.Hom.exists_preimage_eq_nonvanishingLocus`).

In particular, `c : X ⟶ Q` is determined, up to a unique isomorphism under `X`, by a positive power
of the class of `c^* b`, for one class `b` on `Q` relatively ample over `S`. No finiteness condition
on `S` and no properness of `X` or `Q` over `S` is assumed.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple`:

* `existsUnique_comp_eq`: the factorization of `h` through `c`.
* `existsUnique_iso`: uniqueness of such morphisms `c` with relatively ample classes that pull back
  to classes with a common power.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Theorem 2.1.27 (semiample fibrations), where the contraction defined by a semiample line
  bundle on a normal projective variety does not depend on the power used. The comparison there is
  by curves of degree zero in the fibres; the argument here is by nonvanishing loci and holds for
  schemes over any base.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X S : Scheme.{u}}

/-- **Factorization through a surjective morphism with `c_* 𝒪_X = 𝒪_Q`.** Let `c : X ⟶ Q` be a
surjective morphism such that `Γ(Q, U) ⟶ Γ(X, c⁻¹ U)` is an isomorphism for every open `U` of `Q`,
for instance a contraction, and `h : X ⟶ Z` a morphism, both over `S`, and let `b` be a class on `Z`
relatively ample over `S`. If `(h^* b)ⁿ = c^* a` for some `n > 0` and some class `a` on `Q`, then
there is a unique morphism `g : Q ⟶ Z` with `c ≫ g = h`. It is a morphism over `S`, as `c` is an
epimorphism. -/
theorem IsRelativelyAmple.existsUnique_comp_eq {Q Z : Scheme.{u}} {p : Z ⟶ S}
    {b : LineBundleClass Z} (hb : b.IsRelativelyAmple p) (c : X ⟶ Q) [Surjective c]
    (hc : ∀ U, IsIso (c.app U)) (h : X ⟶ Z) {q : Q ⟶ S} (w : c ≫ q = h ≫ p) {n : ℕ} (hn : 0 < n)
    {a : LineBundleClass Q}
    (hab : LineBundleClass.pullback c a = LineBundleClass.pullback h b ^ n) :
    ∃! g : Q ⟶ Z, c ≫ g = h := by
  refine c.existsUnique_comp_eq_of_forall_exists_preimage_le hc h fun x ↦ ?_
  obtain ⟨A, rfl⟩ := mk_surjective a
  -- Near `h x` there is an affine open `U` such that `h⁻¹ U` is the nonvanishing locus of a section
  -- over the preimage of `q⁻¹ W` of a power of `c^* A`.
  have H := (hb.pow hn).exists_preimage_eq_nonvanishingLocus ((InvertibleSheaf.pullback c).obj A)
    (by rw [pullback_pow, ← hab, pullback_mk]) (h x)
  rw [← w] at H
  obtain ⟨d, W, s, U, -, -, hU, -, hx, hs⟩ := H
  -- The module underlying the pullback of `Aᵈ` is by definition the pullback of the module
  -- underlying `Aᵈ` (`InvertibleSheaf.pullback_obj_obj`).
  let α : (TauCeti.tensorPow ((InvertibleSheaf.pullback c).obj A) d).obj ≅
      (Scheme.Modules.pullback c).obj (TauCeti.tensorPow A d).obj :=
    (SheafOfModules.isInvertible X).ι.mapIso ((InvertibleSheaf.pullback c).mapTensorPowIso A d).symm
  -- `(c ≫ q) ⁻¹ᵁ W` is `c ⁻¹ᵁ q ⁻¹ᵁ W` by definition (`Scheme.Hom.comp_preimage`).
  obtain ⟨E, hE⟩ := c.exists_preimage_eq_nonvanishingLocus (TauCeti.tensorPow A d).obj
    (U := q ⁻¹ᵁ W) (fun V _ _ ↦ (ConcreteCategory.bijective_of_isIso (c.app V)).2) (α.hom.app _ s)
  have hEU : c ⁻¹ᵁ E = h ⁻¹ᵁ U :=
    hE.trans ((Scheme.Modules.nonvanishingLocus_hom_app α s).trans hs.symm)
  exact ⟨U, ⟨U, 𝟙 _, hU, inferInstance⟩, E, hEU.ge hx, hEU.le⟩

/-- **A surjective morphism with `c_* 𝒪_X = 𝒪_Q` is determined by a power of the pullback of a
relatively ample class.** Let `c₁ : X ⟶ Q₁` and `c₂ : X ⟶ Q₂` be surjective morphisms over `S` that
induce isomorphisms on functions over every open, for instance contractions, and `b₁` and `b₂`
classes on `Q₁` and `Q₂`, relatively ample over `S`. If `(c₁^* b₁)ᵐ = (c₂^* b₂)ⁿ` for some
`m, n > 0`, then there is a unique isomorphism `e : Q₁ ≅ Q₂` with `c₁ ≫ e = c₂`. It is an
isomorphism over `S`, as `c₁` is an epimorphism. -/
theorem IsRelativelyAmple.existsUnique_iso {Q₁ Q₂ : Scheme.{u}} {q₁ : Q₁ ⟶ S} {q₂ : Q₂ ⟶ S}
    {b₁ : LineBundleClass Q₁} {b₂ : LineBundleClass Q₂} (hb₁ : b₁.IsRelativelyAmple q₁)
    (hb₂ : b₂.IsRelativelyAmple q₂) (c₁ : X ⟶ Q₁) (c₂ : X ⟶ Q₂) [Surjective c₁] [Surjective c₂]
    (hc₁ : ∀ U, IsIso (c₁.app U)) (hc₂ : ∀ U, IsIso (c₂.app U)) (w : c₁ ≫ q₁ = c₂ ≫ q₂)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hab : LineBundleClass.pullback c₁ b₁ ^ m = LineBundleClass.pullback c₂ b₂ ^ n) :
    ∃! e : Q₁ ≅ Q₂, c₁ ≫ e.hom = c₂ := by
  obtain ⟨g₁, hg₁, hu⟩ := hb₂.existsUnique_comp_eq c₁ hc₁ c₂ w hn ((pullback_pow c₁ b₁ m).trans hab)
  obtain ⟨g₂, hg₂, -⟩ :=
    hb₁.existsUnique_comp_eq c₂ hc₂ c₁ w.symm hm ((pullback_pow c₂ b₂ n).trans hab.symm)
  have : Epi c₁ := c₁.epi_of_surjective_of_app_injective fun U ↦
    (ConcreteCategory.bijective_of_isIso (c₁.app U)).1
  have : Epi c₂ := c₂.epi_of_surjective_of_app_injective fun U ↦
    (ConcreteCategory.bijective_of_isIso (c₂.app U)).1
  exact ⟨⟨g₁, g₂, (cancel_epi c₁).mp (by rw [reassoc_of% hg₁, hg₂, Category.comp_id]),
    (cancel_epi c₂).mp (by rw [reassoc_of% hg₂, hg₁, Category.comp_id])⟩, hg₁,
    fun e he ↦ Iso.ext (hu e.hom he)⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
