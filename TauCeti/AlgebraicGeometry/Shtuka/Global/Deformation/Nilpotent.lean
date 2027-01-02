/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Deformation.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Thickening

/-!
# Global shtukas along nilpotent thickenings

Let `k` be a finite field and let `i : S₀ ⟶ S` be the inclusion of a closed subscheme over `k` with
nilpotent ideal sheaf. We compare global shtukas over `S` and over `S₀`.

* *Rigidity.* If `X` is separated and smooth of relative dimension one over `k`, a morphism of
  global shtukas over `S` is determined by its restriction to `S₀`
  (`TauCeti.AlgebraicGeometry.GlobalShtuka.faithful_baseChange_of_isNilpotent`). In particular an
  automorphism which is the identity over `S₀` is the identity. Thus shtukas have no infinitesimal
  automorphisms, which is the infinitesimal form of the unramifiedness of the diagonal of the stack
  of shtukas. This differs from vector bundles on `X`, which usually have infinitesimal
  automorphisms.
* *Shtukas without legs.* If the modifications are isomorphisms on all of `S × X`, base change to
  `S₀` is an equivalence of categories, for every `X`
  (`TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_baseChange_of_isNilpotent`). Hence shtukas
  without legs deform uniquely, which is the lifting property that makes the stack of these shtukas
  formally étale over `k`.

Rigidity needs the condition on `X`. For `X = Spec k` the graph of a leg is all of `S × X`, so that
there is no condition on the modification at the leg, and a shtuka with one leg is a pair of vector
bundles `E₀` and `E₁ ≅ Frob_S^* E₀` on `S`. Let the ideal sheaf `I` of `S₀` satisfy `I ^ q = 0`, and
let `ε ≠ 0` be an endomorphism of `E₀ = 𝒪_S^n` whose matrix has entries in `I`. The Frobenius twist
of `1 + ε` is the identity, since it raises the entries of `ε` to the `q`-th power. So `1 + ε` on
`E₀` and the identity on `E₁` form a nontrivial automorphism of the shtuka, which is the identity
over `S₀`.

Both results are first proved when the `q`-power Frobenius of `S` factors as `r ≫ i`. Then the last
bundle of a shtuka over `S` is determined by the restriction of its first bundle to `S₀`. For
`S₀ = S` they show that base change along Frobenius is faithful, and an equivalence if there are no
legs. In general a power of Frobenius factors through `i`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.faithful_baseChange_of_comp_eq`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.faithful_baseChange_of_comp_eq_pow`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.faithful_baseChange_of_isNilpotent`: rigidity;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_baseChange_of_comp_eq`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_baseChange_of_comp_eq_pow`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_baseChange_of_isNilpotent`: shtukas without
  legs deform uniquely.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 2.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S₀ : Over (Spec (.of k))} {ha : Nat.card k = p ^ a}
  {I I₀ : Type*} [Fintype I] [Fintype I₀] {m n : ℕ}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {c₀ : I₀ → Fin m} {x₀ : I₀ → (S₀ ⟶ Over.mk f)}
  {i : S₀ ⟶ S} {r : S ⟶ S₀}

/-- Base change along the `(s + 1)`-fold iterate of the `q`-power Frobenius of `S` is base change
along the `q`-power Frobenius followed by base change along its `s`-fold iterate. The intermediate
legs `y` are arbitrary legs for which both base changes are defined. -/
private noncomputable def baseChangeIsoOfEqPowSucc {c' : I₀ → Fin m}
    {x' : I₀ → (S ⟶ Over.mk f)} {s : ℕ} {φ : S ⟶ S}
    (hφ : φ = (End.of (qPowerFrobeniusOver k a ha S) ^ (s + 1)).asHom)
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
    (y : I → (S ⟶ Over.mk f))
    (h₁ : ∀ j, legsCompl c y j ≤
      baseChangeMap f (qPowerFrobeniusOver k a ha S) ⁻¹ᵁ legsCompl c x j)
    (h₂ : ∀ j, legsCompl c' x' j ≤
      baseChangeMap f (End.of (qPowerFrobeniusOver k a ha S) ^ s).asHom ⁻¹ᵁ legsCompl c y j) :
    baseChange (ha := ha) (n := n) (qPowerFrobeniusOver k a ha S) h₁ ⋙ baseChange _ h₂ ≅
      baseChange φ h :=
  -- As in `baseChangeComp`: `baseChange φ` is `GlobalShtuka.pullback (baseChangeMap f φ)`, by
  -- definition.
  pullbackCompIsoOfEq h₁ (by rw [hφ, pow_succ', End.mul_asHom, baseChangeMap_comp]) h₂

section Rigidity

/-- If the `q`-power Frobenius of `S` is a composite `r ≫ i`, two morphisms of global shtukas over
`S` with the same base change along `i` agree on the last bundle. -/
theorem app_last_eq_of_baseChange_map_eq (hr : r ≫ i = qPowerFrobeniusOver k a ha S)
    (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j)
    {E F : GlobalShtuka ha c n x} {φ ψ : E ⟶ F}
    (e : (baseChange i h).map φ = (baseChange i h).map ψ) :
    φ.hom.hom.app (Fin.last m) = ψ.hom.hom.app (Fin.last m) := by
  have e₀ : (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map (φ.hom.hom.app 0) =
      (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map (ψ.hom.hom.app 0) :=
    -- The components of the base change of a morphism are the pullbacks of its components, by
    -- definition.
    congr(($e).hom.hom.app 0)
  rw [← cancel_epi (lastBundleIso hr E).hom, ← lastBundleIso_hom_naturality, e₀,
    lastBundleIso_hom_naturality]

/-- **Rigidity of global shtukas, one step.** Let the `q`-power Frobenius of `S` be a composite
`r ≫ i`, for instance let `i` be the inclusion of a closed subscheme whose ideal sheaf `I` satisfies
`I ^ q = 0`. If restriction of vector bundles to the complements of the graphs of the legs is
faithful, base change of global shtukas along `i` is faithful. -/
theorem faithful_baseChange_of_comp_eq (hr : r ≫ i = qPowerFrobeniusOver k a ha S)
    (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j)
    (hU : ∀ j, (FiniteLocallyFreeSheaf.pullback (legsCompl c x j).ι).Faithful) :
    (baseChange (ha := ha) (n := n) i h).Faithful where
  map_injective e := (forget ha c n x).map_injective
    (ModificationChain.hom_ext_of_app hU (Fin.last m) (app_last_eq_of_baseChange_map_eq hr h e))

variable [IsSeparated f] [SmoothOfRelativeDimension 1 f]

/-- Let `X` be separated and smooth of relative dimension one over `k`. Base change of global
shtukas along an iterate of the `q`-power Frobenius of `S` is faithful. -/
private theorem faithful_baseChange_of_eq_qPowerFrobeniusOver_pow {c' : I₀ → Fin m}
    {x' : I₀ → (S ⟶ Over.mk f)} (s : ℕ) {φ : S ⟶ S}
    (hφ : φ = (End.of (qPowerFrobeniusOver k a ha S) ^ s).asHom)
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j) :
    (baseChange (ha := ha) (n := n) φ h).Faithful := by
  induction s generalizing φ x with
  | zero =>
    exact faithful_baseChange_of_comp_eq (r := qPowerFrobeniusOver k a ha S)
      (by rw [hφ, pow_zero, End.one_asHom, Category.comp_id]) h fun _ ↦ inferInstance
  | succ s ih =>
    have h' := legsCompl_eq_preimage_of_comp_eq (x := x) c (qPowerFrobeniusOver k a ha S)
      fun _ ↦ rfl
    have := faithful_baseChange_of_comp_eq (ha := ha) (n := n) (c := c) (x := x) (c₀ := c)
      (x₀ := fun j ↦ qPowerFrobeniusOver k a ha S ≫ x j)
      (Category.id_comp (qPowerFrobeniusOver k a ha S)) (fun j ↦ (h' j).le) fun _ ↦ inferInstance
    have h₂ j := (h j).trans_eq
      (by rw [hφ, pow_succ', End.mul_asHom, baseChangeMap_comp, Scheme.Hom.comp_preimage, ← h'])
    have := ih rfl h₂
    exact .of_iso (baseChangeIsoOfEqPowSucc hφ h _ (fun j ↦ (h' j).le) h₂)

/-- Let `X` be separated and smooth of relative dimension one over `k`. If an iterate of the
`q`-power Frobenius of `S` is a composite `r ≫ i`, base change of global shtukas along `i` is
faithful. -/
theorem faithful_baseChange_of_comp_eq_pow {s : ℕ}
    (hr : r ≫ i = (End.of (qPowerFrobeniusOver k a ha S) ^ s).asHom)
    (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j) :
    (baseChange (ha := ha) (n := n) i h).Faithful := by
  have h' := legsCompl_eq_preimage_of_comp_eq (x := x₀) c₀ r fun _ ↦ rfl
  let R := baseChange (ha := ha) (n := n) (c := c₀) (x := x₀) (c' := c₀)
    (x' := fun j ↦ r ≫ x₀ j) r fun j ↦ (h' j).le
  have := faithful_baseChange_of_eq_qPowerFrobeniusOver_pow (ha := ha) (n := n) (c := c) (x := x)
    (c' := c₀) (x' := fun j ↦ r ≫ x₀ j) s hr fun j ↦ by
      rw [h', baseChangeMap_comp, Scheme.Hom.comp_preimage]
      exact Scheme.Hom.preimage_mono _ (h j)
  have : (baseChange (ha := ha) (n := n) i h ⋙ R).Faithful :=
    Functor.Faithful.of_iso (baseChangeComp r i h _).symm
  exact .of_comp _ R

/-- **Rigidity of global shtukas.** Let `X` be separated and smooth of relative dimension one over
the finite field `k` and let `i : S₀ ⟶ S` be a closed immersion over `k` with nilpotent ideal sheaf.
A morphism of global shtukas over `S` is determined by its base change to `S₀`. In particular a
global shtuka has no infinitesimal automorphisms. -/
theorem faithful_baseChange_of_isNilpotent (i : S₀ ⟶ S) [IsClosedImmersion i.left]
    (hI : IsNilpotent i.left.ker)
    (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j) :
    (baseChange (ha := ha) (n := n) i h).Faithful :=
  have ⟨_, _, hr, _⟩ := exists_comp_eq_qPowerFrobeniusOver_pow_of_isNilpotent ha i hI
  faithful_baseChange_of_comp_eq_pow hr h

end Rigidity

section NoLeg

/-- **Deformations of global shtukas without legs, one step.** Let both composites of `i : S₀ ⟶ S`
and `r : S ⟶ S₀` be the `q`-power Frobenius morphisms. If the modifications are defined on all of
`S × X` and of `S₀ × X`, base change of global shtukas along `i` is an equivalence. -/
theorem isEquivalence_baseChange_of_comp_eq (hr : r ≫ i = qPowerFrobeniusOver k a ha S)
    (hi : i ≫ r = qPowerFrobeniusOver k a ha S₀)
    (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j)
    (hU : ∀ j, legsCompl c x j = ⊤) (hU₀ : ∀ j, legsCompl c₀ x₀ j = ⊤) :
    (baseChange (ha := ha) (n := n) i h).IsEquivalence where
  faithful := faithful_baseChange_of_comp_eq hr h fun j ↦
    have := FiniteLocallyFreeSheaf.isEquivalence_pullback_ι_of_eq_top (hU j)
    inferInstance
  full := ⟨fun {E F} φ ↦ by
    -- Extend the morphism which `φ` prescribes on the last bundle to the chains over `S`.
    obtain ⟨u, hu⟩ := ModificationChain.exists_hom_app_eq_of_eq_top hU (C := E.chain)
      (D := F.chain) (Fin.last m) ((lastBundleIso hr E).inv ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f r)).map (φ.hom.hom.app 0) ≫
          (lastBundleIso hr F).hom)
    rw [Iso.eq_inv_comp] at hu
    -- It restricts to `φ`, since it does so on the last bundle.
    have hφ : φ.hom.hom = (ModificationChain.pullback (baseChangeMap f i) h).map u := by
      have := ModificationChain.isEquivalence_bundleFunctor_of_eq_top (n := n) hU₀ (Fin.last m)
      refine (ModificationChain.bundleFunctor n (legsCompl c₀ x₀) (Fin.last m)).map_injective
        (ObjectProperty.hom_ext _ ?_)
      have h₁ := (CategoryTheory.Functor.map_comp _ _ _).symm.trans
        ((congrArg (FiniteLocallyFreeSheaf.pullback (baseChangeMap f i)).map hu).trans
          (CategoryTheory.Functor.map_comp _ _ _))
      have e (E : GlobalShtuka ha c n x) := lastBundleIso_baseChange_hom hr hi h E
      -- The bundles of a base change are the pullbacks of the bundles, by definition.
      exact (cancel_epi (lastBundleIso hi ((baseChange i h).obj E)).hom).mp
        ((lastBundleIso_hom_naturality hi φ).symm.trans ((congrArg (_ ≫ ·) (e F)).trans
          (h₁.symm.trans (congrArg (· ≫ _) (e E).symm))))
    have ⟨ψ, _, hψ⟩ := exists_hom_of_baseChange hr h φ u hφ hu.symm
    exact ⟨ψ, hψ⟩⟩
  essSurj := ⟨fun E ↦ by
    -- The constant chain of the prescribed last bundle extends the chain of `E`.
    let C := (ModificationChain.const n (legsCompl c x)).obj
      ((FiniteLocallyFreeSheaf.FixedRank.pullback (baseChangeMap f r)).obj (E.chain.bundle 0))
    obtain ⟨u, hu⟩ := ModificationChain.exists_iso_hom_app_eq_of_eq_top hU₀ (C := E.chain)
      (D := (ModificationChain.pullback (baseChangeMap f i) h).obj C) (Fin.last m)
      (lastBundleIso hi E).symm
    refine (exists_baseChange_iso_iff hr h hi E).mpr ⟨C, u, Iso.refl _, ?_⟩
    rw [hu]
    -- The last bundle of the pullback of `C` is the pullback of the prescribed bundle, by
    -- definition.
    exact (Iso.hom_inv_id _).trans (CategoryTheory.Functor.map_id _ _).symm⟩

/-- Base change of global shtukas without legs along an iterate of the `q`-power Frobenius of `S` is
an equivalence. -/
private theorem isEquivalence_baseChange_of_eq_qPowerFrobeniusOver_pow {c' : I₀ → Fin m}
    {x' : I₀ → (S ⟶ Over.mk f)} (s : ℕ) {φ : S ⟶ S}
    (hφ : φ = (End.of (qPowerFrobeniusOver k a ha S) ^ s).asHom)
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
    (hU : ∀ j, legsCompl c x j = ⊤) (hU' : ∀ j, legsCompl c' x' j = ⊤) :
    (baseChange (ha := ha) (n := n) φ h).IsEquivalence := by
  induction s generalizing φ with
  | zero =>
    have hφ' : φ = 𝟙 S := by rw [hφ, pow_zero, End.one_asHom]
    exact isEquivalence_baseChange_of_comp_eq (r := qPowerFrobeniusOver k a ha S)
      (by rw [hφ', Category.comp_id]) (by rw [hφ', Category.id_comp]) h hU hU'
  | succ s ih =>
    have := isEquivalence_baseChange_of_comp_eq (ha := ha) (n := n) (c₀ := c) (x₀ := x)
      (Category.id_comp (qPowerFrobeniusOver k a ha S)) (Category.comp_id _)
      (fun j ↦ hU j ▸ le_top) hU hU
    have := ih rfl fun j ↦ hU j ▸ le_top
    exact Functor.isEquivalence_of_iso (baseChangeIsoOfEqPowSucc hφ h x _ _)

/-- Let both composites of `i : S₀ ⟶ S` and `r : S ⟶ S₀` be the `s`-fold iterates of the `q`-power
Frobenius morphisms. If the modifications are defined on all of `S × X` and of `S₀ × X`, base change
of global shtukas along `i` is an equivalence. -/
theorem isEquivalence_baseChange_of_comp_eq_pow {s : ℕ}
    (hr : r ≫ i = (End.of (qPowerFrobeniusOver k a ha S) ^ s).asHom)
    (hi : i ≫ r = (End.of (qPowerFrobeniusOver k a ha S₀) ^ s).asHom)
    (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j)
    (hU : ∀ j, legsCompl c x j = ⊤) (hU₀ : ∀ j, legsCompl c₀ x₀ j = ⊤) :
    (baseChange (ha := ha) (n := n) i h).IsEquivalence := by
  let B := baseChange (ha := ha) (n := n) i h
  let R := baseChange (ha := ha) (n := n) (c := c₀) (x := x₀) (c' := c) (x' := x) r
    fun j ↦ hU₀ j ▸ le_top
  have : (B ⋙ R).IsEquivalence :=
    have := isEquivalence_baseChange_of_eq_qPowerFrobeniusOver_pow (ha := ha) (n := n) s hr
      (fun j ↦ hU j ▸ le_top) hU hU
    Functor.isEquivalence_of_iso (baseChangeComp r i h _).symm
  have : (R ⋙ B).IsEquivalence :=
    have := isEquivalence_baseChange_of_eq_qPowerFrobeniusOver_pow (ha := ha) (n := n) s hi
      (fun j ↦ hU₀ j ▸ le_top) hU₀ hU₀
    Functor.isEquivalence_of_iso (baseChangeComp i r _ h).symm
  have : B.Faithful := .of_comp _ R
  have : R.Faithful := .of_comp _ B
  have : R.Full := .of_comp_faithful _ B
  exact { full := .of_comp_faithful _ R
          essSurj := Functor.essSurj_of_comp_fully_faithful _ R }

/-- **Global shtukas without legs deform uniquely.** Let `i : S₀ ⟶ S` be a closed immersion over the
finite field `k` with nilpotent ideal sheaf. If the modifications are defined on all of `S × X` and
of `S₀ × X`, base change of global shtukas along `i` is an equivalence. -/
theorem isEquivalence_baseChange_of_isNilpotent (i : S₀ ⟶ S) [IsClosedImmersion i.left]
    (hI : IsNilpotent i.left.ker)
    (h : ∀ j, legsCompl c₀ x₀ j ≤ baseChangeMap f i ⁻¹ᵁ legsCompl c x j)
    (hU : ∀ j, legsCompl c x j = ⊤) (hU₀ : ∀ j, legsCompl c₀ x₀ j = ⊤) :
    (baseChange (ha := ha) (n := n) i h).IsEquivalence :=
  have ⟨_, _, hr, hi⟩ := exists_comp_eq_qPowerFrobeniusOver_pow_of_isNilpotent ha i hI
  isEquivalence_baseChange_of_comp_eq_pow hr hi h hU hU₀

end NoLeg

end TauCeti.AlgebraicGeometry.GlobalShtuka
