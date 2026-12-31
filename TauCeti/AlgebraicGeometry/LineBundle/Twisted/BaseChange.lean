/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.PowSections
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Base change of the sections over the nonvanishing locus of a section of a line bundle

Let `g : Y ⟶ X` be a morphism of schemes, `F` a quasi-coherent sheaf and `L` an invertible sheaf on
`X`, and `s` a section of `L` over a quasi-compact quasi-separated open `U`, with nonvanishing locus
`X_s`. Let `V ⊆ g⁻¹ U` be a quasi-compact quasi-separated open, and `V'` the nonvanishing locus in
`V` of the pull-back of `s`. The module `Γ(X_s, F)` is the colimit of the modules `Γ(U, F ⊗ Lⁿ)`
along `t ↦ t ⊗ s` (Hartshorne, Lemma II.5.14), and `Γ(V', g^* F)` is in the same way the colimit of
the modules `Γ(V, g^* (F ⊗ Lⁿ))`. Tensor products commute with colimits. So, for a commutative
semiring `B` that is an algebra over a commutative semiring `A`, acting on sections over `V` and
over `U`: if the formation of `Γ(U, F ⊗ Lⁿ)` commutes with the base change to `B` for infinitely
many `n`, so does the formation of `Γ(X_s, F)`.

The colimit is not constructed. Injectivity of `B ⊗ Γ(X_s, F) → Γ(V', g^* F)` comes from the lifting
of relations (`AlgebraicGeometry.Scheme.Hom.eventually_exists_sum_smul_pullbackSectionsLE_eq_zero`):
a relation `∑ bᵢ g^*(xᵢ) = 0` over `V'` lifts for every large `n` to a relation `∑ bᵢ g^*(yᵢ) = 0`
over `V`, where `yᵢ` restricts to `xᵢ ⊗ sⁿ`. Surjectivity comes from the extension of sections of
`g^* F` over `V'` to `V` after multiplication by a power of the pull-back of `s`.

## Main result

* `AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE_nonvanishingLocus`: base change for
  the sections over `X_s` from base change for the sections of infinitely many twists over `U`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Lemma II.5.14, for the vanishing and
  the extension of sections after multiplication by a power of `s`. The statement on base change is
  not in the source: it follows from that lemma on `X` and on `Y` and the fact that tensor products
  commute with colimits.
* The proof of injectivity uses the lifting of relations as
  `AlgebraicGeometry.Scheme.Modules.flat_sections_nonvanishingLocus` uses its case of one scheme.
* [The Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace TauCeti
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

universe u

noncomputable section

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules) {L : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- **Base change of the sections over a nonvanishing locus.** Let `g : Y ⟶ X` be a morphism of
schemes, `F` a quasi-coherent and `L` an invertible sheaf on `X`, let `U ⊆ X` and `V ⊆ g⁻¹ U` be
quasi-compact quasi-separated opens, and let `s` be a section of `L` over `U`, with nonvanishing
locus `X_s`; let `V'` be the nonvanishing locus in `V` of the pull-back of `s`. Let `B` be a
commutative semiring that is an algebra over a commutative semiring `A`, and let `A` act on
`Γ(X_s, F)` through a homomorphism `φ : A → Γ(U, 𝒪_X)`, and `B` on `Γ(V', g^* F)` through a
homomorphism `φ' : B → Γ(V, 𝒪_Y)`, such that the pull-back `Γ(X_s, F) → Γ(V', g^* F)` is linear over
`A`. Suppose that for infinitely many `n` the actions of `A` on `Γ(U, F ⊗ Lⁿ)` and of `B` on
`Γ(V, g^* (F ⊗ Lⁿ))` are those through `φ` and `φ'`, and the pull-back from the first module to the
second is linear over `A` and makes the second the base change to `B` of the first. Then
`Γ(V', g^* F)` is the base change to `B` of `Γ(X_s, F)`.

The module structures and the linear map `ρ'` are given by the caller, with equations `hs`, `hs'`,
`hρ'` that say what they are. The corresponding equations for the twists are part of `hbc`: they are
assumed only for the infinitely many `n` in it. -/
theorem isBaseChange_pullbackSectionsLE_nonvanishingLocus [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) {V : Y.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (hVc : IsCompact (V : Set Y)) (hVs : IsQuasiSeparated (V : Set Y))
    (s : Γ(L, U)) {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    (φ : A →+* Γ(X, U)) (φ' : B →+* Γ(Y, V))
    [∀ n, Module A Γ(F ⊗ tensorPow L n, U)]
    [∀ n, Module A Γ((pullback g).obj (F ⊗ tensorPow L n), V)]
    [∀ n, Module B Γ((pullback g).obj (F ⊗ tensorPow L n), V)]
    [∀ n, IsScalarTower A B Γ((pullback g).obj (F ⊗ tensorPow L n), V)]
    (hbc : ∃ᶠ n in Filter.atTop,
      (∀ (a : A) (y : Γ(F ⊗ tensorPow L n, U)), a • y = φ a • y) ∧
      (∀ (b : B) (z : Γ((pullback g).obj (F ⊗ tensorPow L n), V)), b • z = φ' b • z) ∧
      ∃ ρ : Γ(F ⊗ tensorPow L n, U) →ₗ[A] Γ((pullback g).obj (F ⊗ tensorPow L n), V),
        (∀ y, ρ y = g.pullbackSectionsLE (F ⊗ tensorPow L n) U V hV y) ∧ IsBaseChange B ρ)
    {V' : Y.Opens}
    (hV' : V' = ((pullback g).obj L).nonvanishingLocus (g.pullbackSectionsLE L U V hV s))
    [Module A Γ(F, L.nonvanishingLocus s)] [Module A Γ((pullback g).obj F, V')]
    [Module B Γ((pullback g).obj F, V')] [IsScalarTower A B Γ((pullback g).obj F, V')]
    (hs : ∀ (a : A) (x : Γ(F, L.nonvanishingLocus s)),
      a • x = X.presheaf.map (homOfLE (L.nonvanishingLocus_le s)).op (φ a) • x)
    (hs' : ∀ (b : B) (z : Γ((pullback g).obj F, V')),
      b • z = Y.presheaf.map (homOfLE (hV'.trans_le (nonvanishingLocus_le _))).op (φ' b) • z)
    (ρ' : Γ(F, L.nonvanishingLocus s) →ₗ[A] Γ((pullback g).obj F, V'))
    (hρ' : ∀ x, ρ' x = g.pullbackSectionsLE F (L.nonvanishingLocus s) V'
      (hV'.trans_le (g.nonvanishingLocus_pullbackSectionsLE_le hV s)) x) :
    IsBaseChange B ρ' := by
  subst hV'
  refine IsBaseChange.iff_liftBaseChange_bijective.mpr ⟨?_, fun z ↦ ?_⟩
  · -- `B` may have no negatives; with the factors exchanged the tensor product is still a group.
    let c := TensorProduct.comm A Γ(F, L.nonvanishingLocus s) B
    rw [← EquivLike.injective_comp c, ← LinearMap.coe_restrictScalars A,
      ← LinearEquiv.coe_toLinearMap c, ← LinearMap.coe_comp, injective_iff_map_eq_zero]
    intro z hz
    -- A relation over `V'` lifts to a relation over `V`, for an `n` with base change; there it is
    -- trivial, and division by `sⁿ` carries this back to the sections over `X_s`.
    obtain ⟨k, x, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
    simp only [c, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sum,
      LinearMap.restrictScalars_apply, TensorProduct.comm_tmul, LinearMap.liftBaseChange_tmul,
      hs', hρ'] at hz
    obtain ⟨n, ⟨y, hy, hyx⟩, hφ, hφ', ρ, hρ, hn⟩ :=
      ((g.eventually_exists_sum_smul_pullbackSectionsLE_eq_zero F
        hU hU' hV hVc s (fun i ↦ φ' (b i)) x hz).and_frequently hbc).exists
    obtain ⟨σ, hσ, hσr⟩ := exists_addMonoidHom_eq_iff_map_eq_tmulRight_tensorPowSection F s n
    let σ' : Γ(F ⊗ tensorPow L n, U) →ₗ[A] Γ(F, L.nonvanishingLocus s) :=
      { σ with
        map_smul' := fun a y ↦
          (congrArg σ (hφ a y)).trans ((hσr (φ a) y).trans (hs a (σ y)).symm) }
    have h0 : ∑ i, y i ⊗ₜ[A] b i = 0 := by
      apply (TensorProduct.comm A _ B).injective
      apply hn.liftBaseChange_injective
      simp only [map_sum, TensorProduct.comm_tmul, LinearMap.liftBaseChange_tmul, hφ', hρ, hy,
        map_zero]
    have h1 := congrArg (σ'.rTensor B) h0
    simp only [map_sum, LinearMap.rTensor_tmul, map_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ⊗ₜ[A] b i) ((hσ _ _).mpr (hyx i)).symm
  · -- For large `n` the section `z ⊗ s'ⁿ` over `V'` extends to `V`; for an `n` with base change
    -- the extension is a combination of pull-backs, which are then divided by `sⁿ`.
    let s' := g.pullbackSectionsLE L U V hV s
    obtain ⟨n, ⟨t, ht⟩, -, hφ', ρ, hρ, hn⟩ :=
      ((eventually_exists_map_eq_tmulRight_tensorPowSection
        (L := (pullback g).obj L) ((pullback g).obj F) hVc hVs s' z).and_frequently hbc).exists
    obtain ⟨c, hc⟩ := (IsBaseChange.iff_liftBaseChange_bijective.mp hn).2
      (((pullback g).mapTensorTensorPowIso F L n).inv.app V t)
    obtain ⟨k, b, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq c
    obtain ⟨σ, hσ, -⟩ := exists_addMonoidHom_eq_iff_map_eq_tmulRight_tensorPowSection F s n
    refine ⟨∑ i, b i ⊗ₜ σ (y i), ?_⟩
    -- It is enough to compare after tensoring with the `n`-th power of the pull-back of `s`.
    apply (((pullback g).obj F).bijective_tmulRight_tensorPowSection_map_nonvanishingLocus s' n).1
    rw [← ht, ← ((pullback g).mapTensorTensorPowIso F L n).modules_inv_hom_id_app_apply V t, ← hc]
    simp only [map_sum, LinearMap.liftBaseChange_tmul, hs', hρ', hφ', hρ, LinearMap.map_smul,
      Modules.Hom.app_smul, Scheme.Modules.map_smul, s',
      g.map_mapTensorTensorPowIso_hom_app_pullbackSectionsLE F hV _ (nonvanishingLocus_le _)
        (g.nonvanishingLocus_pullbackSectionsLE_le hV s) ((hσ (y _) _).mp rfl),
      mapTensorPowIso_hom_app_pullbackSectionsLE_tensorPowSection, presheaf_map_pullbackSectionsLE,
      g.pullbackSectionsLE_map L U _ ((nonvanishingLocus_le _).trans hV)]

end

end AlgebraicGeometry.Scheme.Hom
