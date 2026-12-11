/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.Opens
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Global sections of modules pulled back from a field

Let `K` be a field and `b : B ⟶ Spec K` a scheme over `K` whose only global functions are the
constants, in the sense that `b^♯ : K = Γ(Spec K, ⊤) → Γ(B, ⊤)` is surjective; for instance a
proper geometrically integral `K`-scheme. For a quasi-coherent module `N` on `Spec K`, that is a
`K`-vector space `W`, every global section of the pullback `b^* N` is the pullback of an element
of `W` (`AlgebraicGeometry.Scheme.Hom.pullbackSections_surjective_of_appTop_surjective`). In
other words the pullback map `W → Γ(B, b^* N)` is surjective, with no finiteness hypothesis on `W`
and no quasi-compactness hypothesis on `B`. Only surjectivity is proved here: when `B` is empty the
target is zero, so the map need not be injective.

On an affine open `V` of `B` the sections of `b^* N` are `Γ(B, V) ⊗_K W`
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE`), so a basis `(e_j)` of `W`
pulls back to a `Γ(B, V)`-basis of them. The coefficients of a global section `s` in these bases
are compatible with restriction, so for each `j` they glue to a global function of `B`, which is a
constant `a_j`. Only finitely many `a_j` are nonzero, because over a nonempty affine open the
constants inject into the functions, and `s` is the pullback of `∑ⱼ aⱼ eⱼ`.

This is the input from the base needed to show that the higher direct images of a product
`X ×_K B → B` have only the expected global sections.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2(e) (sections of a pullback over an
  affine open).
* [The Stacks Project, Lemma 0BED](https://stacks.math.columbia.edu/tag/0BED), the Künneth formula
  over a field for quasi-compact schemes, as related background; the statement here is not a case
  of it, since `B` need not be quasi-compact.
-/

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {K : Type u} [Field K] {B : Scheme.{u}} (b : B ⟶ Spec (.of K))
  (N : (Spec (.of K)).Modules) [N.IsQuasicoherent]

/-- Over an affine open `V` of `B`, a basis of the global sections of `N` pulls back to a basis of
the sections of `b^* N` over `V`. -/
private lemma exists_basis_pullbackSectionsLE {ι : Type u}
    (e : Module.Basis ι Γ(Spec (.of K), ⊤) Γ(N, ⊤)) {V : B.Opens} (hV : IsAffineOpen V) :
    ∃ E : Module.Basis ι Γ(B, V) Γ((pullback b).obj N, V),
      ∀ j, E j = b.pullbackSectionsLE N ⊤ V le_top (e j) := by
  let : Algebra Γ(Spec (.of K), ⊤) Γ(B, V) := (b.appLE ⊤ V le_top).hom.toAlgebra
  let : Module Γ(Spec (.of K), ⊤) Γ((pullback b).obj N, V) :=
    Module.compHom _ (algebraMap Γ(Spec (.of K), ⊤) Γ(B, V))
  have : IsScalarTower Γ(Spec (.of K), ⊤) Γ(B, V) Γ((pullback b).obj N, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let φ : Γ(N, ⊤) →ₗ[Γ(Spec (.of K), ⊤)] Γ((pullback b).obj N, V) :=
    { toFun := b.pullbackSectionsLE N ⊤ V le_top
      map_add' := map_add _
      map_smul' := (b.pullbackSectionsLE N ⊤ V le_top).map_smulₛₗ }
  have hφ : IsBaseChange Γ(B, V) φ :=
    b.isBaseChange_pullbackSectionsLE N (isAffineOpen_top _) hV le_top (fun _ ↦ rfl) φ
      (fun _ ↦ rfl)
  refine ⟨(Algebra.TensorProduct.basis Γ(B, V) e).map hφ.equiv, fun j ↦ ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, IsBaseChange.equiv_tmul,
    one_smul, LinearMap.coe_mk, AddHom.coe_mk]

omit [N.IsQuasicoherent] in
/-- A section of `b^* N` over `V` is the combination of the pulled-back basis vectors with its
coefficients in the pulled-back basis. -/
private lemma sum_repr_smul {ι : Type u} (e : Module.Basis ι Γ(Spec (.of K), ⊤) Γ(N, ⊤))
    {V : B.Opens} (E : Module.Basis ι Γ(B, V) Γ((pullback b).obj N, V))
    (hE : ∀ j, E j = b.pullbackSectionsLE N ⊤ V le_top (e j)) (t : Γ((pullback b).obj N, V)) :
    (E.repr t).sum (fun j r ↦ r • b.pullbackSectionsLE N ⊤ V le_top (e j)) = t := by
  simp_rw [← hE]
  exact E.linearCombination_repr t

omit [N.IsQuasicoherent] in
/-- In the pulled-back bases, restricting a section from `V` to `V' ≤ V` restricts its
coefficients. -/
private lemma repr_presheaf_map {ι : Type u} (e : Module.Basis ι Γ(Spec (.of K), ⊤) Γ(N, ⊤))
    {V V' : B.Opens} (i : V' ⟶ V) (E : Module.Basis ι Γ(B, V) Γ((pullback b).obj N, V))
    (hE : ∀ j, E j = b.pullbackSectionsLE N ⊤ V le_top (e j))
    (E' : Module.Basis ι Γ(B, V') Γ((pullback b).obj N, V'))
    (hE' : ∀ j, E' j = b.pullbackSectionsLE N ⊤ V' le_top (e j))
    (t : Γ((pullback b).obj N, V)) :
    E'.repr (((pullback b).obj N).presheaf.map i.op t) =
      Finsupp.mapRange (B.presheaf.map i.op) (map_zero _) (E.repr t) := by
  apply E'.repr.symm.injective
  rw [LinearEquiv.symm_apply_apply, E'.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  conv_lhs => rw [← sum_repr_smul b N e E hE t]
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Scheme.Modules.map_smul, hE']
  exact congrArg _ (presheaf_map_pullbackSectionsLE b N ⊤ V le_top i (e j))

include b in
/-- **Global sections of a module pulled back from a field.** Let `b : B ⟶ Spec K` be a scheme
over a field `K` whose global functions are the constants, `b^♯ : Γ(Spec K, ⊤) → Γ(B, ⊤)` being
surjective. Then every global section of the pullback `b^* N` of a quasi-coherent module `N` on
`Spec K` is the pullback of a global section of `N`. -/
theorem pullbackSections_surjective_of_appTop_surjective (hb : Function.Surjective b.appTop) :
    Function.Surjective (b.pullbackSections N ⊤) := by
  intro s
  let : Field Γ(Spec (.of K), ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField K)).toField
  let e := Module.Free.chooseBasis Γ(Spec (.of K), ⊤) Γ(N, ⊤)
  choose E hE using fun (V : B.Opens) (hV : IsAffineOpen V) ↦
    exists_basis_pullbackSectionsLE b N e hV
  -- The coefficients of `s` over the affine opens glue to global functions, which are constants.
  obtain ⟨c, hc_def⟩ : ∃ c : (V : B.Opens) → IsAffineOpen V →
      Module.Free.ChooseBasisIndex Γ(Spec (.of K), ⊤) Γ(N, ⊤) →₀ Γ(B, V), ∀ V hV,
      c V hV = (E V hV).repr (((pullback b).obj N).presheaf.map
        (homOfLE (show V ≤ b ⁻¹ᵁ ⊤ from le_top)).op s) := ⟨_, fun _ _ ↦ rfl⟩
  have hc (V V' : B.Opens) (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (i : V' ⟶ V) (j) :
      B.presheaf.map i.op (c V hV j) = c V' hV' j := by
    rw [hc_def, hc_def, ← Finsupp.mapRange_apply (hf := map_zero _),
      ← repr_presheaf_map b N e i _ (hE V hV) _ (hE V' hV'), ← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    -- Both sides restrict along a morphism `V' ⟶ b⁻¹ ⊤`, and `congr` uses that there is only one.
    congr 3
  choose G hG using fun j ↦ (B.existsUnique_gluing_affineOpens (fun V ↦ c V V.prop j)
    fun V V' h ↦ hc V V' V.prop V'.prop (homOfLE h) j).exists
  choose a ha using fun j ↦ hb (G j)
  have hca (V : B.Opens) (hV : IsAffineOpen V) (j) : c V hV j = b.appLE ⊤ V le_top (a j) := by
    rw [← hG j ⟨V, hV⟩, ← ha j, ← ConcreteCategory.comp_apply,
      ← appLE_map b (le_refl (b ⁻¹ᵁ ⊤)) (homOfLE (show V ≤ b ⁻¹ᵁ ⊤ from le_top)).op, appLE_eq_app]
    -- `b.appTop` is Mathlib's abbreviation for `b.app ⊤`, typed using `b ⁻¹ᵁ ⊤ = ⊤`, which holds
    -- by `rfl` (`Scheme.Hom.preimage_top`).
    rfl
  rcases isEmpty_or_nonempty B with hB | hB
  · have : IsEmpty (b ⁻¹ᵁ ⊤) := ⟨fun x ↦ IsEmpty.false x.val⟩
    exact ⟨0, section_ext_of_isEmpty _ _⟩
  -- Only finitely many constants are nonzero: they inject into the functions on a nonempty
  -- affine open.
  obtain ⟨x⟩ := hB
  obtain ⟨V₀, hV₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have : Nonempty V₀ := ⟨⟨x, hx⟩⟩
  have hfin : (Function.support a).Finite := (c V₀ hV₀).support.finite_toSet.subset fun j hj ↦ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hca]
    exact fun h ↦ hj ((b.appLE ⊤ V₀ le_top).hom.injective (h.trans (map_zero _).symm))
  let a' := Finsupp.ofSupportFinite a hfin
  -- Sections of `b^* N` are determined by their restrictions to the affine opens.
  refine ⟨Finsupp.linearCombination _ e a', sections_ext_of_isAffineOpen fun V hV _ ↦ ?_⟩
  -- Over `V`, both sides are combinations of the pulled-back basis with the coefficients `aⱼ`.
  have hcV : c V hV = Finsupp.mapRange (b.appLE ⊤ V le_top) (map_zero _) a' :=
    Finsupp.ext fun j ↦ (hca V hV j).trans (by simp [a'])
  rw [← sum_repr_smul b N e (E V hV) (hE V hV) (((pullback b).obj N).presheaf.map _ s),
    ← pullbackSectionsLE_apply, ← hc_def, hcV, Finsupp.sum_mapRange_index (by simp),
    Finsupp.linearCombination_apply, map_finsuppSum]
  simp_rw [map_smulₛₗ]

end AlgebraicGeometry.Scheme.Hom
