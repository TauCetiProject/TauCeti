/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport

/-!
# Relabeling fusion bases

An isomorphism of fusion rules `σ : N ≃ N'` turns a fusion basis of a family `S` indexed by the
labels of `N'` into a fusion basis of the family `a ↦ S (σ a)` indexed by the labels of `N`: the
fusion spaces `S (σ a) ⊗ S (σ b) ⟶ S (σ c)` keep their bases, relabeled by the identification
`Fin N_{ab}^c ≃ Fin N'_{σa σb}^{σc}`. The F-symbols extracted from the relabeled basis are the
relabeled F-symbols.

## Main definitions

* `TauCeti.FusionBasis.comap`: the fusion basis of `a ↦ S (σ a)`.

## Main results

* `TauCeti.FusionBasis.comap_refl` and `TauCeti.FusionBasis.comap_comap`: functoriality.
* `TauCeti.FusionBasis.comap_congrIso`: relabeling commutes with transport along isomorphisms of
  the family.
* `TauCeti.FusionBasis.comap_fSymbols`: extraction of F-symbols commutes with relabeling.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1, eq. (177), for the F-matrix in a fusion basis.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Module

universe w v u u' u'' u'''

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable {ι : Type u'} {ι' : Type u''} {S : ι' → C} {N : FusionRules ι} {N' : FusionRules ι'}

private theorem basis_of_eq_unit_left (φ : FusionBasis R S N') {e : ι'} (h : N'.unit = e) (a : ι')
    (i : Fin (N'.N e a a)) :
    φ.basis e a a i =
      ((φ.unitIso ≪≫ eqToIso (congrArg S h)).inv ▷ S a) ≫ (λ_ (S a)).hom := by
  subst h
  rw [Subsingleton.elim i (N'.unitLeft a), φ.basis_unitLeft]
  simp

private theorem basis_of_eq_unit_right (φ : FusionBasis R S N') {e : ι'} (h : N'.unit = e) (a : ι')
    (i : Fin (N'.N a e a)) :
    φ.basis a e a i =
      (S a ◁ (φ.unitIso ≪≫ eqToIso (congrArg S h)).inv) ≫ (ρ_ (S a)).hom := by
  subst h
  rw [Subsingleton.elim i (N'.unitRight a), φ.basis_unitRight]
  simp

/-- Relabel a fusion basis along an isomorphism of fusion rules `σ`: a fusion basis of the family
`S` for `N'` gives one of the family `a ↦ S (σ a)` for `N`. -/
def comap (φ : FusionBasis R S N') (σ : N.Equiv N') : FusionBasis R (fun a ↦ S (σ a)) N where
  unitIso := φ.unitIso ≪≫ eqToIso (congrArg S σ.map_unit.symm)
  basis a b c := (φ.basis (σ a) (σ b) (σ c)).reindex (σ.finCongr a b c).symm
  basis_unitLeft a := by
    rw [Basis.reindex_apply]
    exact φ.basis_of_eq_unit_left σ.map_unit.symm (σ a) _
  basis_unitRight a := by
    rw [Basis.reindex_apply]
    exact φ.basis_of_eq_unit_right σ.map_unit.symm (σ a) _

variable (φ : FusionBasis R S N') (σ : N.Equiv N')

/-- The basis vectors of a relabeled fusion basis. -/
@[simp]
theorem comap_basis (a b c : ι) (i : Fin (N.N a b c)) :
    (φ.comap σ).basis a b c i = φ.basis (σ a) (σ b) (σ c) (σ.finCongr a b c i) := by
  rw [comap, Basis.reindex_apply, Equiv.symm_symm]

/-- The unit identification of a relabeled fusion basis. -/
@[simp]
theorem comap_unitIso :
    (φ.comap σ).unitIso = φ.unitIso ≪≫ eqToIso (congrArg S σ.map_unit.symm) :=
  (rfl)

/-- The basis vectors of a fusion basis at equal labels agree, up to the identifications of the
objects. -/
private theorem basis_eq_of_eq {a a' b b' c c' : ι'} (ha : a = a') (hb : b = b') (hc : c = c')
    {i : Fin (N'.N a b c)} {i' : Fin (N'.N a' b' c')} (hi : (i : ℕ) = i') :
    φ.basis a' b' c' i' = ((eqToIso (congrArg S ha)).inv ⊗ₘ (eqToIso (congrArg S hb)).inv) ≫
      φ.basis a b c i ≫ (eqToIso (congrArg S hc)).hom := by
  subst ha hb hc
  obtain rfl := Fin.ext hi
  simp

private theorem comap_of_apply_eq {τ : N'.Equiv N'} (h : ∀ a, τ a = a) :
    φ.comap τ = φ.congrIso fun a ↦ eqToIso (congrArg S (h a).symm) := by
  apply FusionBasis.ext
  · rw [comap_unitIso, congrIso_unitIso]
  · funext a b c
    refine Basis.eq_of_apply_eq fun i ↦ ?_
    rw [comap_basis, congrIso_basis]
    exact φ.basis_eq_of_eq (h a).symm (h b).symm (h c).symm
      (FusionRules.Equiv.coe_finCongr _ i).symm

/-- Relabeling along the identity does nothing, up to the identifications `S (refl a) = S a`. -/
theorem comap_refl : φ.comap (FusionRules.Equiv.refl N') =
    φ.congrIso fun a ↦ eqToIso (congrArg S (FusionRules.Equiv.refl_apply a).symm) :=
  φ.comap_of_apply_eq FusionRules.Equiv.refl_apply

/-- Relabeling along the unit of the group of relabelings does nothing, up to the identifications
`S ((1 : N'.Equiv N') a) = S a`. -/
theorem comap_one : φ.comap (1 : N'.Equiv N') =
    φ.congrIso fun a ↦ eqToIso (congrArg S (FusionRules.Equiv.one_apply a).symm) :=
  φ.comap_of_apply_eq FusionRules.Equiv.one_apply

/-- Relabeling along `σ` and then along `τ` is relabeling along the composite of `τ` and `σ`, up to
the identifications `S ((τ.trans σ) a) = S (σ (τ a))`. -/
theorem comap_comap {ι'' : Type u'''} {N'' : FusionRules ι''} (τ : N''.Equiv N) :
    (φ.comap σ).comap τ = (φ.comap (τ.trans σ)).congrIso
      fun a ↦ eqToIso (congrArg S (FusionRules.Equiv.trans_apply τ σ a)) := by
  apply FusionBasis.ext
  · ext
    simp
  · funext a b c
    refine Basis.eq_of_apply_eq fun i ↦ ?_
    rw [comap_basis, comap_basis, congrIso_basis, comap_basis]
    refine φ.basis_eq_of_eq (FusionRules.Equiv.trans_apply τ σ a)
      (FusionRules.Equiv.trans_apply τ σ b) (FusionRules.Equiv.trans_apply τ σ c) ?_
    simp only [FusionRules.Equiv.coe_finCongr]

/-- Relabeling commutes with transport along isomorphisms of the family. -/
theorem comap_congrIso {T : ι' → C} (e : ∀ a, S a ≅ T a) :
    (φ.congrIso e).comap σ = (φ.comap σ).congrIso fun a ↦ e (σ a) := by
  refine FusionBasis.ext (Iso.ext ?_) (funext fun a ↦ funext fun b ↦ funext fun c ↦
    Module.Basis.eq_of_apply_eq fun i ↦ ?_)
  · simp only [congrIso_unitIso, comap_unitIso, Iso.trans_hom, Category.assoc, eqToIso.hom,
      eqToHom_iso_hom_naturality e σ.map_unit.symm]
  · simp only [congrIso_basis, comap_basis]

/-- The left family of a relabeled fusion basis. -/
theorem comap_left (a b c d : ι) (x : N.Left a b c d) :
    (φ.comap σ).left a b c d x =
      φ.left (σ a) (σ b) (σ c) (σ d) (σ.leftCongr a b c d x) := by
  obtain ⟨e, i, j⟩ := x
  rw [left_mk, FusionRules.Equiv.leftCongr_mk, left_mk, comap_basis, comap_basis]

/-- The right family of a relabeled fusion basis. -/
theorem comap_right (a b c d : ι) (y : N.Right a b c d) :
    (φ.comap σ).right a b c d y =
      φ.right (σ a) (σ b) (σ c) (σ d) (σ.rightCongr a b c d y) := by
  obtain ⟨f, k, l⟩ := y
  rw [right_mk, FusionRules.Equiv.rightCongr_mk, right_mk, comap_basis, comap_basis]

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [HasFiniteBiproducts C]
  [MonoidalPreadditive C] [MonoidalLinear R C]

/-- **Extraction commutes with relabeling.** The F-symbols extracted from the fusion basis relabeled
along `σ : N ≃ N'` are those extracted from the original one, relabeled along `σ⁻¹`. -/
@[simp]
theorem comap_fSymbols (hS : IsSplitSimpleFamily R S) :
    (φ.comap σ).fSymbols (hS.comp_equiv σ.toEquiv) = (φ.fSymbols hS).reindex σ.symm := by
  symm
  refine (φ.comap σ).eq_fSymbols_of_left_eq (hS.comp_equiv σ.toEquiv) fun a b c d x ↦ ?_
  rw [comap_left, φ.left_eq_fSymbols hS, ← (σ.rightCongr a b c d).sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [comap_right, ← FSymbols.reindex_F_leftCongr σ, FSymbols.reindex_reindex_symm]

end TauCeti.FusionBasis
