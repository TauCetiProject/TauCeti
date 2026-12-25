/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.RepresentationTheory.Level.LocalOperators
import TauCeti.RepresentationTheory.Coinduced.Higman

/-!
# Base data, forms of principal level and Higman operators

Let `E` be a CM field and `V` a hermitian space over `E` with an adelic frame, with finite adelic
unitary group `G_f`, maximal level `K₀ ⊆ G_f` and finite rational points `Γ_f`. Fix a
representation `ρ` of the archimedean group on a module `W` over a commutative ring `R`, so that
the functions coinduced from `ρ` carry the action of `G_f` by right translation.

*Base data* (`TauCeti.FramedHermitianSpace.BaseLevel`) are a finite conjugation-stable set `S` of
places, a module `D` of forms of a fixed type at `S` (kept by every operator on coinduced functions
that keeps the algebraic modular forms and commutes with the integral elements supported on `S`,
and acted on by an open subgroup through a character of its components at `S`), and an integer `c`
divisible by `|Γ_f ∩ g K₀ g⁻¹|` for every `g`.

Let `w : J → places` be a family of places and `K_S ⊆ K₀` the integral elements supported away
from `S`. The forms of `D` fixed by the kernel of reduction `K_S → ∏_j GL_n(k_{w j})` are the forms
of principal level at the `w j`
(`TauCeti.FramedHermitianSpace.BaseLevel.formsOfPrincipalLevel`). Reduction is onto when the `w j`
are distinct, split, pairwise non-conjugate and off `S`
(`TauCeti.FramedHermitianSpace.BaseLevel.residueHom_surjective`), as for Taylor–Wiles places.
The product of the residue groups then acts on the forms of principal level
(`TauCeti.FramedHermitianSpace.BaseLevel.residueRep`), and its fixed forms are those fixed by all
of `K_S`, the forms of base level
(`TauCeti.FramedHermitianSpace.BaseLevel.mem_formsOfBaseLevel_iff_forall_residueRep_eq`).

The main result is `TauCeti.FramedHermitianSpace.BaseLevel.exists_higman_operator`: for finitely
many places `w j` off `S` and every finite group `Δ` with an injective homomorphism `ψ` into
`∏_j GL_n(k_{w j})`, there is an operator `Ψ` on the forms of principal level with
`∑_{d ∈ Δ} ψ(d)⁻¹ Ψ ψ(d) = c`. It multiplies a form pointwise by a function `G_f → ℕ`, so it keeps
every lattice of forms cut out by ultrametric conditions on values, such as the integral forms.

## Main definitions

* `TauCeti.FramedHermitianSpace.BaseLevel V ρ c`: base data;
  `TauCeti.FramedHermitianSpace.BaseLevel.ofAlgebraicModularForms`: those of all forms.
* `TauCeti.FramedHermitianSpace.BaseLevel.awayLevel`: the subgroup `K_S`.
* `TauCeti.FramedHermitianSpace.BaseLevel.residueHom`: reduction `K_S → ∏_j GL_n(k_{w j})`.
* `TauCeti.FramedHermitianSpace.BaseLevel.formsOfPrincipalLevel`,
  `TauCeti.FramedHermitianSpace.BaseLevel.formsOfBaseLevel`: the forms of principal level at the
  places `w j` and the forms of base level.
* `TauCeti.FramedHermitianSpace.BaseLevel.residueRep`: the action of `∏_j GL_n(k_{w j})`.

## Main results

* `TauCeti.FramedHermitianSpace.BaseLevel.residueHom_surjective`: reduction at distinct split
  places off `S`, no two conjugate, is surjective on `K_S`.
* `exists_formsOfPrincipalLevel_le_algebraicModularFormsOfLevel`, in the namespace
  `TauCeti.FramedHermitianSpace.BaseLevel`: the forms of principal level at finitely many places
  are forms of a unitary level.
* `TauCeti.FramedHermitianSpace.BaseLevel.residueRep_unique`: the residue action is the only one
  through which `K_S` acts by right translation.
* `TauCeti.FramedHermitianSpace.BaseLevel.mem_formsOfBaseLevel_iff_forall_residueRep_eq`: the
  fixed forms of the residue action are the forms of base level.
* `TauCeti.FramedHermitianSpace.BaseLevel.residueRep_apply_mem`: the residue action keeps every
  lattice kept by `K_S`.
* `TauCeti.FramedHermitianSpace.BaseLevel.exists_higman_operator`: the Higman operator.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  141 (1995), 553–572.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181, §3.

## Attribution

Adapted from `New.Patching.BaseLevel`, `New.Patching.BaseLevel.formsOfLevel`,
`New.Patching.BaseLevel.residueRep`,
`New.Patching.BaseLevel.mem_formsOfLevel_empty_iff_residueRep_fixed` and
`New.Patching.BaseLevel.exists_higman_operator` in `src/Lib/GaloisRep/TaylorWiles.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC; descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean)). There the forms are complex forms of a
weight on the standard definite space; here the space, the coefficients and the places are
arbitrary, and the operators come from `Representation.quotientToInvariantsInf` and
`MonoidHom.exists_higman_operator_coind`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open IsLocalRing Representation

namespace TauCeti

namespace FramedHermitianSpace

open finiteAdelicUnitaryGroup integralAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  (ρ : Representation R (infiniteAdelicUnitaryGroup E s) W) (c : ℕ)

/-- **Base data** for the coinduced functions of coefficients `ρ` on `V`: a finite set `places` of
finite places, stable under conjugation; a module `forms` of algebraic modular forms of a fixed
type at `places`; and a natural number `c` divisible by the order of `Γ_f ∩ g K₀ g⁻¹` for every
`g ∈ G_f`, where `Γ_f` are the finite rational points and `K₀` is the maximal level. -/
structure BaseLevel where
  /-- The finite set of places of the type, stable under conjugation. -/
  places : Set (HeightOneSpectrum (𝓞 E))
  /-- `places` is stable under conjugation. -/
  preimage_conjPlace_places : conjPlace ⁻¹' places = places
  /-- `places` is finite. -/
  finite_places : places.Finite
  /-- The forms of the fixed type at `places`. -/
  forms : Submodule R (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))
  /-- The forms of the type are algebraic modular forms. -/
  forms_le : forms ≤ (V.algebraicModularForms ρ).toSubmodule
  /-- `forms` is kept by every operator that keeps the algebraic modular forms and commutes with
  the integral elements supported on `places`. -/
  forms_le_comap (T : Module.End R (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))) :
    (V.algebraicModularForms ρ).toSubmodule ≤ (V.algebraicModularForms ρ).toSubmodule.comap T →
    (∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι places,
      Commute (coind V.finiteRationalEmbedding (V.coefficientRep ρ) k) T) → forms ≤ forms.comap T
  /-- Some open subgroup acts on `forms` by a character, through its components at `places`. -/
  exists_isOpen_character : ∃ (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : K →* R),
    IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)) ∧ ∀ f ∈ forms, ∀ k : K,
      coind V.finiteRationalEmbedding (V.coefficientRep ρ)
        (cut E ι places preimage_conjPlace_places k) f = χ k • f
  /-- `c` is a multiple of the order of `Γ_f ∩ g K₀ g⁻¹` for every `g`. -/
  natCard_mackeySubgroup_dvd (g : finiteAdelicUnitaryGroup E ι) :
    Nat.card (mackeySubgroup g (integralAdelicUnitaryGroup E ι) V.finiteRationalPoints) ∣ c

namespace BaseLevel

/-- The **base data of all algebraic modular forms**: no places of a type, and `c` a multiple of the
order of `Γ_f ∩ g K₀ g⁻¹` for every `g`. -/
def ofAlgebraicModularForms (hc : ∀ g, Nat.card
    (mackeySubgroup g (integralAdelicUnitaryGroup E ι) V.finiteRationalPoints) ∣ c) :
    BaseLevel V ρ c where
  places := ∅
  preimage_conjPlace_places := Set.preimage_empty
  finite_places := Set.finite_empty
  forms := (V.algebraicModularForms ρ).toSubmodule
  forms_le := le_rfl
  forms_le_comap _ hT _ := hT
  exists_isOpen_character := ⟨integralAdelicUnitaryGroup E ι, 1,
    isOpen_integralAdelicUnitaryGroup E ι, fun f _ k ↦ by simp⟩
  natCard_mackeySubgroup_dvd := hc

/-- The forms of `ofAlgebraicModularForms` are all algebraic modular forms. -/
@[simp]
theorem forms_ofAlgebraicModularForms (hc : ∀ g, Nat.card
    (mackeySubgroup g (integralAdelicUnitaryGroup E ι) V.finiteRationalPoints) ∣ c) :
    (ofAlgebraicModularForms V ρ c hc).forms = (V.algebraicModularForms ρ).toSubmodule :=
  (rfl)

/-- `ofAlgebraicModularForms` has no places of a type. -/
@[simp]
theorem places_ofAlgebraicModularForms (hc : ∀ g, Nat.card
    (mackeySubgroup g (integralAdelicUnitaryGroup E ι) V.finiteRationalPoints) ∣ c) :
    (ofAlgebraicModularForms V ρ c hc).places = ∅ :=
  (rfl)

variable {V ρ c} (D : BaseLevel V ρ c)

local notation "𝒞" => coind V.finiteRationalEmbedding (V.coefficientRep ρ)

/-- The subgroup `K_S` of the integral elements supported away from the places of the type. -/
def awayLevel : Subgroup (finiteAdelicUnitaryGroup E ι) :=
  integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι D.placesᶜ

/-- `K_S` consists of the integral elements supported away from the places of the type. -/
@[simp]
theorem mem_awayLevel_iff {k : finiteAdelicUnitaryGroup E ι} :
    k ∈ D.awayLevel ↔ k ∈ integralAdelicUnitaryGroup E ι ∧ k ∈ supportedOn E ι D.placesᶜ :=
  Subgroup.mem_inf

/-- `K_S` lies in the maximal level. -/
theorem awayLevel_le : D.awayLevel ≤ integralAdelicUnitaryGroup E ι :=
  inf_le_left

/-- The places away from the type are stable under conjugation. -/
theorem preimage_conjPlace_compl_places : conjPlace ⁻¹' D.placesᶜ = D.placesᶜ := by
  rw [Set.preimage_compl, D.preimage_conjPlace_places]

/-- The forms of the type are kept by `K_S`, which commutes with the elements supported on the
places of the type. -/
theorem apply_mem_forms (k : D.awayLevel)
    {f : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} (hf : f ∈ D.forms) :
    𝒞 k f ∈ D.forms :=
  D.forms_le_comap _ (fun _ hf' ↦ (V.algebraicModularForms ρ).apply_mem_toSubmodule _ hf')
    (fun _ hk ↦ (commute_of_mem_supportedOn_of_disjoint disjoint_compl_right
      hk.2 (D.mem_awayLevel_iff.1 k.property).2).map 𝒞) hf

variable {J : Type*} (w : J → HeightOneSpectrum (𝓞 E))

/-- Reduction at the places `w j` on the subgroup `K_S`. -/
def residueHom : D.awayLevel →* ∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E)) :=
  (residuePi E ι w).comp (Subgroup.inclusion D.awayLevel_le)

/-- `residueHom` is reduction at the places `w j` of the element of `K₀`. -/
theorem residueHom_apply (k : D.awayLevel) :
    D.residueHom w k = residuePi E ι w (Subgroup.inclusion D.awayLevel_le k) :=
  (rfl)

variable {w} in
/-- Reduction at distinct split places `w j`, no two conjugate and none a place of the type, is
surjective on `K_S`. -/
theorem residueHom_surjective (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (hS : ∀ j, w j ∉ D.places) : Function.Surjective (D.residueHom w) := fun x ↦ by
  obtain ⟨g, hg, rfl⟩ := exists_mem_supportedOn_residuePi_eq (ι := ι) hw hconj x
  refine ⟨⟨g, g.property, supportedOn_mono (fun v hv ↦ ?_) hg⟩, D.residueHom_apply w _⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hv
  rcases hj with rfl | rfl
  · exact hS j
  · rw [Set.mem_compl_iff, ← Set.mem_preimage, D.preimage_conjPlace_places]
    exact hS j

/-- The **forms of principal level** at the places `w j`: the forms of the type fixed by the
elements of `K_S` that reduce to `1` at every `w j`. -/
def formsOfPrincipalLevel : Submodule R (coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) :=
  D.forms ⊓ invariants ((𝒞).comp ((D.residueHom w).ker.map D.awayLevel.subtype).subtype)

/-- The forms of principal level are the forms of the type invariant under the kernel of
reduction. -/
theorem formsOfPrincipalLevel_def : D.formsOfPrincipalLevel w =
    D.forms ⊓ invariants ((𝒞).comp ((D.residueHom w).ker.map D.awayLevel.subtype).subtype) :=
  (rfl)

/-- The **forms of base level**: the forms of the type fixed by `K_S`. -/
def formsOfBaseLevel : Submodule R (coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) :=
  D.forms ⊓ invariants ((𝒞).comp D.awayLevel.subtype)

/-- A form lies in the forms of principal level when it is a form of the type fixed by the
elements of `K_S` that reduce to `1` at the places `w j`. -/
@[simp]
theorem mem_formsOfPrincipalLevel_iff {f : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    f ∈ D.formsOfPrincipalLevel w ↔
      f ∈ D.forms ∧ ∀ k : D.awayLevel, D.residueHom w k = 1 → 𝒞 k f = f := by
  simp only [formsOfPrincipalLevel, Submodule.mem_inf, mem_invariants, MonoidHom.comp_apply,
    Subgroup.coe_subtype]
  exact and_congr_right fun _ ↦ ⟨fun h k hk ↦ h ⟨k, k, hk, rfl⟩,
    fun h ⟨_, k, hk, hkg⟩ ↦ hkg ▸ h k hk⟩

variable {w} in
/-- The forms of principal level at finitely many places `w j` are forms of level `(L, χ)` for
some unitary level `L` and character `χ` of `L`. -/
theorem exists_formsOfPrincipalLevel_le_algebraicModularFormsOfLevel [Finite J] :
    ∃ (L : Subgroup (finiteAdelicUnitaryGroup E ι)) (χ : L →* R),
      IsUnitaryLevel L ∧ D.formsOfPrincipalLevel w ≤ V.algebraicModularFormsOfLevel ρ L χ := by
  -- `L` is the intersection of the open subgroup of the base data with the elements of `K₀`
  -- reducing to `1` at the places `w j`
  obtain ⟨K, χ, hK, hχ⟩ := D.exists_isOpen_character
  have hL : IsUnitaryLevel (K ⊓ residueLevel E ι w ⊥) :=
    ⟨inf_le_right.trans (residueLevel_le_integralAdelicUnitaryGroup E ι _ _),
      hK.inter (isUnitaryLevel_residueLevel (Set.finite_range _)).isOpen⟩
  refine ⟨_, χ.comp (Subgroup.inclusion inf_le_left), hL, fun f hf ↦ ?_⟩
  rw [mem_formsOfPrincipalLevel_iff] at hf
  rw [mem_algebraicModularFormsOfLevel_iff]
  refine ⟨D.forms_le hf.1, fun k g ↦ ?_⟩
  -- `k` is its cut along the places of the type, acting by `χ`, times its cut along the
  -- complement, which lies in `K_S` and reduces to `1` at the places `w j`
  have hk₀ : (k : finiteAdelicUnitaryGroup E ι) ∈ integralAdelicUnitaryGroup E ι :=
    hL.le_integralAdelicUnitaryGroup k.property
  have hk₁ : cut E ι D.places D.preimage_conjPlace_places k ∈
      integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι D.places :=
    ⟨cut_mem_integralAdelicUnitaryGroup _ hk₀, cut_mem_supportedOn _ _⟩
  have hk₂ : cut E ι D.placesᶜ D.preimage_conjPlace_compl_places k ∈ D.awayLevel :=
    D.mem_awayLevel_iff.2 ⟨cut_mem_integralAdelicUnitaryGroup _ hk₀, cut_mem_supportedOn _ _⟩
  have hred : D.residueHom w ⟨_, hk₂⟩ = 1 := by
    obtain ⟨hg, hk⟩ := mem_residueLevel_iff.1 (Subgroup.mem_inf.1 k.property).2
    rw [Subgroup.mem_bot] at hk
    have hmul : (⟨k, hg⟩ : integralAdelicUnitaryGroup E ι) =
        ⟨_, hk₁.1⟩ * ⟨_, (D.mem_awayLevel_iff.1 hk₂).1⟩ :=
      Subtype.ext
        (cut_mul_cut_compl D.preimage_conjPlace_places (k : finiteAdelicUnitaryGroup E ι)).symm
    rw [residueHom_apply]
    funext i
    rw [residuePi_apply, Pi.one_apply]
    by_cases hi : w i ∈ D.places
    · exact residueProj_eq_one_of_mem_supportedOn (cut_mem_supportedOn _ _)
        (Set.notMem_compl_iff.2 hi)
    · have hki := congrFun hk i
      rw [hmul, map_mul, Pi.mul_apply, residuePi_apply, residuePi_apply,
        residueProj_eq_one_of_mem_supportedOn hk₁.2 hi, one_mul] at hki
      exact hki
  have hfix : 𝒞 (cut E ι D.placesᶜ D.preimage_conjPlace_compl_places k) f = f :=
    hf.2 ⟨_, hk₂⟩ hred
  have h₁ := hχ f hf.1 (Subgroup.inclusion inf_le_left k)
  rw [Subgroup.coe_inclusion] at h₁
  have hchar : 𝒞 k f = χ (Subgroup.inclusion inf_le_left k) • f := by
    conv_lhs =>
      rw [← cut_mul_cut_compl D.preimage_conjPlace_places (k : finiteAdelicUnitaryGroup E ι)]
    rw [map_mul, mul_apply_eq_comp, hfix, h₁]
  simpa using congrArg (fun φ : coindV _ _ ↦ φ.val g) hchar

/-- A form lies in the forms of base level when it is a form of the type fixed by `K_S`. -/
@[simp]
theorem mem_formsOfBaseLevel_iff {f : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    f ∈ D.formsOfBaseLevel ↔ f ∈ D.forms ∧ ∀ k : D.awayLevel, 𝒞 k f = f := by
  simp only [formsOfBaseLevel, Submodule.mem_inf, mem_invariants, MonoidHom.comp_apply,
    Subgroup.coe_subtype]

/-- The forms of base level are forms of principal level. -/
theorem formsOfBaseLevel_le_formsOfPrincipalLevel :
    D.formsOfBaseLevel ≤ D.formsOfPrincipalLevel w := fun _ hf ↦
  (D.mem_formsOfPrincipalLevel_iff w).2 ⟨(D.mem_formsOfBaseLevel_iff.1 hf).1,
    fun k _ ↦ (D.mem_formsOfBaseLevel_iff.1 hf).2 k⟩

/-- The **action of `∏_j GL_n(k_{w j})`** on the forms of principal level at the places `w j`,
when reduction maps `K_S` onto it: an element acts by right translation by any of its lifts to
`K_S`. -/
noncomputable def residueRep (hsurj : Function.Surjective (D.residueHom w)) :
    Representation R (∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E)))
      (D.formsOfPrincipalLevel w) :=
  (𝒞).quotientToInvariantsInf (D.residueHom w) hsurj D.forms D.apply_mem_forms

variable {w}

/-- The reduction of `k ∈ K_S` acts as right translation by `k`. -/
@[simp]
theorem coe_residueRep_residueHom_apply (hsurj : Function.Surjective (D.residueHom w))
    (k : D.awayLevel) (y : D.formsOfPrincipalLevel w) :
    (D.residueRep w hsurj (D.residueHom w k) y : coindV _ _) = 𝒞 k y :=
  (𝒞).quotientToInvariantsInf_apply_apply _ _ _ _ k y

/-- **Uniqueness of the residue action**: it is the only action on the forms of principal level
in which the reduction of each `k ∈ K_S` acts as right translation by `k`. -/
theorem residueRep_unique (hsurj : Function.Surjective (D.residueHom w))
    {σ : Representation R (∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E)))
      (D.formsOfPrincipalLevel w)}
    (hσ : ∀ (k : D.awayLevel) (y : D.formsOfPrincipalLevel w),
      (σ (D.residueHom w k) y : coindV _ _) = 𝒞 k y) :
    σ = D.residueRep w hsurj :=
  (𝒞).quotientToInvariantsInf_unique _ hsurj _ _ hσ

/-- The residue action keeps every lattice of coinduced functions that `K_S` keeps: it is the
restriction of `Representation.quotientToInvariantsEndPreserving`. -/
theorem residueRep_apply_mem (hsurj : Function.Surjective (D.residueHom w)) {R' : Type*}
    [CommSemiring R'] [Module R' (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))]
    [SMul R' R] [SMulCommClass R R' (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))]
    [IsScalarTower R' R (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))]
    {Λ : Submodule R' (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))}
    (hΛ : ∀ k : D.awayLevel, ∀ f ∈ Λ, 𝒞 k f ∈ Λ) (x) {y : D.formsOfPrincipalLevel w}
    (hy : (y : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) ∈ Λ) :
    (D.residueRep w hsurj x y : coindV _ _) ∈ Λ := by
  have h := ((𝒞).quotientToInvariantsEndPreserving (D.residueHom w) hsurj D.forms
    D.apply_mem_forms Λ hΛ x).property
  rw [val_quotientToInvariantsEndPreserving] at h
  exact (Submodule.mem_endPreserving R).1 h y hy

/-- **The fixed forms of the residue action are the forms of base level.** -/
theorem mem_formsOfBaseLevel_iff_forall_residueRep_eq
    (hsurj : Function.Surjective (D.residueHom w)) (y : D.formsOfPrincipalLevel w) :
    (y : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) ∈ D.formsOfBaseLevel ↔
      ∀ x, D.residueRep w hsurj x y = y :=
  (𝒞).mem_inf_invariants_iff_forall_quotientToInvariantsInf_eq _ _ _ _ y

/-- **Higman operator at finitely many places.** Let no place `w j` be a place of the type, let
reduction map `K_S` onto `∏_j GL_n(k_{w j})`, and let `ψ` be an injective homomorphism from a
finite group `Δ` into it. Some operator `Ψ` on the forms of principal level at the `w j` has
`∑_{d ∈ Δ} ψ(d⁻¹) Ψ ψ(d) = c` for the residue action. It multiplies a form pointwise by a
function `u : G_f → ℕ`. -/
theorem exists_higman_operator [Finite J] (hS : ∀ j, w j ∉ D.places)
    (hsurj : Function.Surjective (D.residueHom w)) {Δ : Type*} [Group Δ] [Fintype Δ]
    {ψ : Δ →* ∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E))}
    (hψ : Function.Injective ψ) :
    ∃ (u : finiteAdelicUnitaryGroup E ι → ℕ) (Ψ : Module.End R (D.formsOfPrincipalLevel w)),
      (∀ y g, (Ψ y : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).val g =
        u g • (y : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).val g) ∧
      ∑ d : Δ, D.residueRep w hsurj (ψ d⁻¹) * Ψ * D.residueRep w hsurj (ψ d) = c := by
  -- the stabilisers of `K₀` on `G_f ⧸ Γ_f` have orders dividing `c`
  have h_dvd (q : finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalEmbedding.range) :
      Nat.card (((MulAction.stabilizer (integralAdelicUnitaryGroup E ι) q).map
        (residuePi E ι w)).comap ψ) ∣ c := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      have h := D.natCard_mackeySubgroup_dvd g⁻¹
      rw [finiteRationalPoints_def] at h
      exact (MonoidHom.natCard_comap_map_stabilizer_dvd _ hψ g).trans h
  obtain ⟨u, Ψ₀, hΨ₀, hcomm, hsum⟩ :=
    MonoidHom.exists_higman_operator_coind _ (V.coefficientRep ρ) _ h_dvd
  -- `Ψ₀` commutes with the kernel of reduction, an open subgroup, so it keeps smoothness
  have hamf := V.algebraicModularForms_le_comap_of_commute ρ
    ⟨residueLevel E ι w ⊥, (isUnitaryLevel_residueLevel (Set.finite_range _)).isOpen⟩
    fun u hu ↦ by
      obtain ⟨hu₀, hu₁⟩ := mem_residueLevel_iff.1 hu
      exact hcomm ⟨u, hu₀⟩ (MonoidHom.mem_ker.2 (Subgroup.mem_bot.1 hu₁))
  -- and it commutes with the kernel of reduction, so it keeps the forms of principal level
  have hmaps (y) (hy : y ∈ D.formsOfPrincipalLevel w) : Ψ₀ y ∈ D.formsOfPrincipalLevel w := by
    rw [mem_formsOfPrincipalLevel_iff] at hy ⊢
    refine ⟨D.forms_le_comap Ψ₀ hamf
      (fun k hk ↦ hcomm ⟨k, hk.1⟩ (residuePi_eq_one_of_mem_supportedOn _ hS hk.2)) hy.1,
      fun k hk ↦ ?_⟩
    have h := LinearMap.congr_fun (hcomm (Subgroup.inclusion D.awayLevel_le k)
      (MonoidHom.mem_ker.2 ((D.residueHom_apply w k).symm.trans hk))).eq y
    rw [Subgroup.coe_inclusion, mul_apply_eq_comp, mul_apply_eq_comp, hy.2 k hk] at h
    exact h
  let Ψ : Module.End R (D.formsOfPrincipalLevel w) := Ψ₀.restrict hmaps
  refine ⟨u, Ψ, fun y g ↦ hΨ₀ y g, ?_⟩
  -- lift each `ψ d` to `K_S` and compare with the identity of `Ψ₀`
  choose lift hlift using fun d ↦ hsurj (ψ d)
  have h := hsum (fun d ↦ Subgroup.inclusion D.awayLevel_le (lift d))
    fun d ↦ (D.residueHom_apply w _).symm.trans (hlift d)
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  have hy := LinearMap.congr_fun h (y : coindV _ _)
  rw [LinearMap.sum_apply, natCast_apply_eq_smul] at hy
  rw [LinearMap.sum_apply, Submodule.coe_sum, natCast_apply_eq_smul, Submodule.coe_smul_of_tower,
    ← hy]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show ψ d⁻¹ = D.residueHom w (lift d)⁻¹ by rw [map_inv, map_inv, hlift], ← hlift d]
  simp only [mul_apply_eq_comp, coe_residueRep_residueHom_apply, Ψ, LinearMap.restrict_apply,
    Subgroup.coe_inclusion, Subgroup.coe_inv]

end BaseLevel

end FramedHermitianSpace

end TauCeti
