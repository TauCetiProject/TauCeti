/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.TaylorWilesPlaces
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.RepresentationTheory.Level.LocalOperators
import TauCeti.RepresentationTheory.Coinduced.Higman

/-!
# Taylor–Wiles places, base data and Higman operators

Let `E` be a CM field and `V` a hermitian space over `E` with an adelic frame, with finite adelic
unitary group `G_f`, maximal level `K₀ ⊆ G_f` and finite rational points `Γ_f`. Fix a
representation `ρ` of the archimedean group on a module `W` over a commutative ring `R`, so that
the functions coinduced from `ρ` carry the action of `G_f` by right translation.

*Taylor–Wiles places* of modulus `m` (`TauCeti.GaloisRep.TaylorWilesPlaces`) are Frobenius data
at split places `w j` (each distinct from its conjugate), no two equal or conjugate, with
`m ∣ q_{w j} - 1`. *Base data*
(`TauCeti.FramedHermitianSpace.BaseLevel`) are a finite conjugation-stable set `S` of places, a
module `D` of forms of a fixed type at `S` (kept by every operator on coinduced functions that
keeps the algebraic modular forms and commutes with the integral elements supported on `S`, and
acted on by an open subgroup through a character of its components at `S`), and an integer `c`
divisible by `|Γ_f ∩ g K₀ g⁻¹|` for every `g`.

For Taylor–Wiles places off `S`, let `K_S ⊆ K₀` be the integral elements supported away from `S`.
Reduction at the places `w j` maps `K_S` onto `∏_j GL_n(k_{w j})`. The forms of `D` fixed by its
kernel are the forms of principal level at the `w j`
(`TauCeti.FramedHermitianSpace.BaseLevel.formsOfLevel`); the product of the residue groups acts on
them (`TauCeti.FramedHermitianSpace.BaseLevel.residueRep`), and its fixed forms are those fixed by
all of `K_S`, the forms of base level
(`TauCeti.FramedHermitianSpace.BaseLevel.mem_formsOfBaseLevel_iff_forall_residueRep_eq`).

The main result is `TauCeti.FramedHermitianSpace.BaseLevel.exists_higman_operator`: for every
finite group `Δ` with an injective homomorphism `ψ` into `∏_j GL_n(k_{w j})`, there is an operator
`Ψ` on the forms of principal level with `∑_{d ∈ Δ} ψ(d)⁻¹ Ψ ψ(d) = c`. It multiplies a form
pointwise by a function `G_f → ℕ`, so it keeps every lattice of forms cut out by ultrametric
conditions on values, such as the integral forms.

## Main definitions

* `TauCeti.FramedHermitianSpace.BaseLevel V ρ c`: base data;
  `TauCeti.FramedHermitianSpace.BaseLevel.ofAlgebraicModularForms`: those of all forms.
* `TauCeti.FramedHermitianSpace.BaseLevel.awayLevel`: the subgroup `K_S`.
* `TauCeti.FramedHermitianSpace.BaseLevel.formsOfLevel`,
  `TauCeti.FramedHermitianSpace.BaseLevel.formsOfBaseLevel`: the forms of principal level at the
  places of `Q` and the forms of base level.
* `TauCeti.FramedHermitianSpace.BaseLevel.residueRep`: the action of `∏_j GL_n(k_{w j})`.

## Main results

* `TauCeti.GaloisRep.TaylorWilesPlaces.residuePi_surjective`: reduction at Taylor–Wiles places is
  surjective.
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
weight on the standard definite space; here the space, the coefficients and the lattice are
arbitrary, and the operators come from `Representation.quotientToInvariantsInf` and
`MonoidHom.exists_higman_operator_coind`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open IsLocalRing Representation

namespace TauCeti

namespace GaloisRep

namespace TaylorWilesPlaces

variable {E J : Type*} [Field E] [NumberField E] [IsCMField E] {m : ℕ}
  (Q : TaylorWilesPlaces E J m)

/-- **Reduction at Taylor–Wiles places is surjective**, already on the integral elements supported
on the places `w j` and their conjugates. -/
theorem exists_mem_supportedOn_residuePi_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ∀ j, GL ι (ResidueField ((Q.place j).adicCompletionIntegers E))) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      (g : finiteAdelicUnitaryGroup E ι) ∈
          finiteAdelicUnitaryGroup.supportedOn E ι (⋃ j, {Q.place j, (Q.place j).conjPlace}) ∧
        integralAdelicUnitaryGroup.residuePi E ι Q.place g = x :=
  integralAdelicUnitaryGroup.exists_mem_supportedOn_residuePi_eq Q.injective_place Q.conjPlace_ne x

/-- **Reduction at Taylor–Wiles places is surjective.** -/
theorem residuePi_surjective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Surjective (integralAdelicUnitaryGroup.residuePi E ι Q.place) :=
  integralAdelicUnitaryGroup.residuePi_surjective Q.injective_place Q.conjPlace_ne

end TaylorWilesPlaces

end GaloisRep

namespace FramedHermitianSpace

open finiteAdelicUnitaryGroup integralAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  (ρ : Representation R (infiniteAdelicUnitaryGroup E s) W) (c : ℕ)

/-- An operator on coinduced functions that commutes with right translation by an open subgroup
keeps the algebraic modular forms. -/
theorem algebraicModularForms_le_comap_of_commute
    {T : Module.End R (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))}
    (L : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hT : ∀ u ∈ L, Commute (coind V.finiteRationalEmbedding (V.coefficientRep ρ) u) T) :
    (V.algebraicModularForms ρ).toSubmodule ≤ (V.algebraicModularForms ρ).toSubmodule.comap T := by
  intro f hf
  obtain ⟨U, hU⟩ := (V.mem_algebraicModularForms_iff ρ).1 hf
  refine (V.mem_algebraicModularForms_iff ρ).2 ⟨U ⊓ L, fun u hu g ↦ ?_⟩
  have hfix : coind V.finiteRationalEmbedding (V.coefficientRep ρ) u f = f :=
    Subtype.ext (funext fun x ↦ by rw [coe_coind_apply]; exact hU u (OpenSubgroup.mem_inf.1 hu).1 x)
  have h := LinearMap.congr_fun (hT u (OpenSubgroup.mem_inf.1 hu).2).eq f
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hfix] at h
  rw [← coe_coind_apply, h]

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
theorem mem_awayLevel_iff {k : finiteAdelicUnitaryGroup E ι} :
    k ∈ D.awayLevel ↔ k ∈ integralAdelicUnitaryGroup E ι ∧ k ∈ supportedOn E ι D.placesᶜ :=
  Subgroup.mem_inf

/-- `K_S` lies in the maximal level. -/
theorem awayLevel_le : D.awayLevel ≤ integralAdelicUnitaryGroup E ι :=
  inf_le_left

/-- The forms of the type are kept by `K_S`, which commutes with the elements supported on the
places of the type. -/
theorem apply_mem_forms (k : D.awayLevel)
    {f : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} (hf : f ∈ D.forms) :
    𝒞 k f ∈ D.forms :=
  D.forms_le_comap _ (fun _ hf' ↦ (V.algebraicModularForms ρ).apply_mem_toSubmodule _ hf')
    (fun _ hk ↦ (commute_of_mem_supportedOn_of_disjoint disjoint_compl_right
      hk.2 (D.mem_awayLevel_iff.1 k.property).2).map 𝒞) hf

variable {J : Type*} {m : ℕ} (Q : GaloisRep.TaylorWilesPlaces E J m)

/-- Reduction at the places of `Q` on the subgroup `K_S`. -/
def residueHom : D.awayLevel →* ∀ j, GL ι (ResidueField ((Q.place j).adicCompletionIntegers E)) :=
  (residuePi E ι Q.place).comp (Subgroup.inclusion D.awayLevel_le)

/-- `residueHom` is reduction at the places of `Q` of the element of `K₀`. -/
theorem residueHom_apply (k : D.awayLevel) :
    D.residueHom Q k = residuePi E ι Q.place (Subgroup.inclusion D.awayLevel_le k) :=
  (rfl)

/-- If no place of `Q` is a place of the type, reduction at `Q` is surjective on `K_S`. -/
theorem residueHom_surjective (hQ : ∀ j, Q.place j ∉ D.places) :
    Function.Surjective (D.residueHom Q) := fun x ↦ by
  obtain ⟨g, hg, rfl⟩ := Q.exists_mem_supportedOn_residuePi_eq (ι := ι) x
  -- `residueHom` is `residuePi` read on `K₀` (`residueHom_apply`), so the last goal is `rfl`
  refine ⟨⟨g, g.property, supportedOn_mono (fun v hv ↦ ?_) hg⟩, rfl⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hv
  rcases hj with rfl | rfl
  · exact hQ j
  · rw [Set.mem_compl_iff, ← Set.mem_preimage, D.preimage_conjPlace_places]
    exact hQ j

/-- The **forms of principal level** at the places of `Q`: the forms of the type fixed by the
elements of `K_S` that reduce to `1` at every place of `Q`. -/
def formsOfLevel : Submodule R (coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) :=
  D.forms ⊓ invariants ((𝒞).comp ((D.residueHom Q).ker.map D.awayLevel.subtype).subtype)

/-- The **forms of base level**: the forms of the type fixed by `K_S`. -/
def formsOfBaseLevel : Submodule R (coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) :=
  D.forms ⊓ invariants ((𝒞).comp D.awayLevel.subtype)

/-- A form lies in the forms of principal level when it is a form of the type fixed by the
elements of `K_S` that reduce to `1` at the places of `Q`. -/
theorem mem_formsOfLevel_iff {f : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    f ∈ D.formsOfLevel Q ↔ f ∈ D.forms ∧ ∀ k : D.awayLevel, D.residueHom Q k = 1 → 𝒞 k f = f := by
  simp only [formsOfLevel, Submodule.mem_inf, mem_invariants, MonoidHom.comp_apply,
    Subgroup.coe_subtype]
  exact and_congr_right fun _ ↦ ⟨fun h k hk ↦ h ⟨k, k, hk, rfl⟩,
    fun h ⟨_, k, hk, hkg⟩ ↦ hkg ▸ h k hk⟩

/-- A form lies in the forms of base level when it is a form of the type fixed by `K_S`. -/
theorem mem_formsOfBaseLevel_iff {f : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)} :
    f ∈ D.formsOfBaseLevel ↔ f ∈ D.forms ∧ ∀ k : D.awayLevel, 𝒞 k f = f := by
  simp only [formsOfBaseLevel, Submodule.mem_inf, mem_invariants, MonoidHom.comp_apply,
    Subgroup.coe_subtype]

/-- The forms of base level are forms of principal level. -/
theorem formsOfBaseLevel_le_formsOfLevel : D.formsOfBaseLevel ≤ D.formsOfLevel Q := fun _ hf ↦
  (D.mem_formsOfLevel_iff Q).2 ⟨(D.mem_formsOfBaseLevel_iff.1 hf).1,
    fun k _ ↦ (D.mem_formsOfBaseLevel_iff.1 hf).2 k⟩

/-- The **action of `∏_j GL_n(k_{w j})`** on the forms of principal level at the places of `Q`:
an element acts by right translation by any of its lifts to `K_S`. -/
noncomputable def residueRep (hQ : ∀ j, Q.place j ∉ D.places) :
    Representation R (∀ j, GL ι (ResidueField ((Q.place j).adicCompletionIntegers E)))
      (D.formsOfLevel Q) :=
  (𝒞).quotientToInvariantsInf (D.residueHom Q) (D.residueHom_surjective Q hQ) D.forms
    D.apply_mem_forms

variable {Q} (hQ : ∀ j, Q.place j ∉ D.places)

/-- The reduction of `k ∈ K_S` acts as right translation by `k`. -/
@[simp]
theorem coe_residueRep_residueHom_apply (k : D.awayLevel) (y : D.formsOfLevel Q) :
    (D.residueRep Q hQ (D.residueHom Q k) y : coindV _ _) = 𝒞 k y :=
  (𝒞).quotientToInvariantsInf_apply_apply _ _ _ _ k y

/-- **The fixed forms of the residue action are the forms of base level.** -/
theorem mem_formsOfBaseLevel_iff_forall_residueRep_eq (y : D.formsOfLevel Q) :
    (y : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) ∈ D.formsOfBaseLevel ↔
      ∀ x, D.residueRep Q hQ x y = y :=
  (𝒞).mem_inf_invariants_iff_forall_quotientToInvariantsInf_eq _ _ _ _ y

/-- The residue action keeps every lattice of coinduced functions that `K_S` keeps. -/
theorem residueRep_apply_mem {R' : Type*} [CommSemiring R'] [Module R' (coindV
    V.finiteRationalEmbedding (V.coefficientRep ρ))]
    {Λ : Submodule R' (coindV V.finiteRationalEmbedding (V.coefficientRep ρ))}
    (hΛ : ∀ k : D.awayLevel, ∀ f ∈ Λ, 𝒞 k f ∈ Λ) (x) {y : D.formsOfLevel Q}
    (hy : (y : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)) ∈ Λ) :
    (D.residueRep Q hQ x y : coindV _ _) ∈ Λ := by
  obtain ⟨k, rfl⟩ := D.residueHom_surjective Q hQ x
  rw [coe_residueRep_residueHom_apply]
  exact hΛ k _ hy

include hQ in
/-- An integral element supported on the places of the type reduces to `1` at the places of
`Q`. -/
theorem residuePi_eq_one {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι D.places) :
    residuePi E ι Q.place ⟨k, hk.1⟩ = 1 := by
  have h := inf_supportedOn_compl_le_residueLevel (H := ⊥) (w := Q.place)
    ⟨hk.1, supportedOn_mono (show D.places ⊆ (Set.range Q.place)ᶜ by
      rintro v hv ⟨j, rfl⟩
      exact hQ j hv) hk.2⟩
  exact Subgroup.mem_bot.1 (coe_mem_residueLevel_iff.1 h)

/-- **Higman operator at Taylor–Wiles places.** Let no place of `Q` be a place of the type, and
let `ψ` be an injective homomorphism from a finite group `Δ` into `∏_j GL_n(k_{w j})`. Some
operator `Ψ` on the forms of principal level at `Q` has `∑_{d ∈ Δ} ψ(d⁻¹) Ψ ψ(d) = c` for the
residue action. It multiplies a form pointwise by a function `u : G_f → ℕ`. -/
theorem exists_higman_operator [Finite J] {Δ : Type*} [Group Δ] [Fintype Δ]
    {ψ : Δ →* ∀ j, GL ι (ResidueField ((Q.place j).adicCompletionIntegers E))}
    (hψ : Function.Injective ψ) :
    ∃ (u : finiteAdelicUnitaryGroup E ι → ℕ) (Ψ : Module.End R (D.formsOfLevel Q)),
      (∀ y g, (Ψ y : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).val g =
        u g • (y : coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).val g) ∧
      ∑ d : Δ, D.residueRep Q hQ (ψ d⁻¹) * Ψ * D.residueRep Q hQ (ψ d) = c := by
  -- the stabilisers of `K₀` on `G_f ⧸ Γ_f` have orders dividing `c`
  have h_dvd (q : finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalEmbedding.range) :
      Nat.card (((MulAction.stabilizer (integralAdelicUnitaryGroup E ι) q).map
        (residuePi E ι Q.place)).comap ψ) ∣ c := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      have h := D.natCard_mackeySubgroup_dvd g⁻¹
      rw [finiteRationalPoints_def] at h
      exact (MonoidHom.natCard_comap_map_stabilizer_dvd _ hψ g).trans h
  obtain ⟨u, Ψ₀, hΨ₀, hcomm, hsum⟩ :=
    MonoidHom.exists_higman_operator_coind _ (V.coefficientRep ρ) _ h_dvd
  -- `Ψ₀` commutes with the kernel of reduction, an open subgroup, so it keeps smoothness
  have hamf := V.algebraicModularForms_le_comap_of_commute ρ
    ⟨residueLevel E ι Q.place ⊥, (isUnitaryLevel_residueLevel (Set.finite_range _)).isOpen⟩
    fun u hu ↦ by
      obtain ⟨hu₀, hu₁⟩ := mem_residueLevel_iff.1 hu
      exact hcomm ⟨u, hu₀⟩ (MonoidHom.mem_ker.2 (Subgroup.mem_bot.1 hu₁))
  -- and it commutes with the kernel of reduction, so it keeps the forms of principal level
  have hmaps (y) (hy : y ∈ D.formsOfLevel Q) : Ψ₀ y ∈ D.formsOfLevel Q := by
    rw [mem_formsOfLevel_iff] at hy ⊢
    refine ⟨D.forms_le_comap Ψ₀ hamf (fun k hk ↦ hcomm ⟨k, hk.1⟩ (D.residuePi_eq_one hQ hk)) hy.1,
      fun k hk ↦ ?_⟩
    have h := LinearMap.congr_fun (hcomm (Subgroup.inclusion D.awayLevel_le k)
      (MonoidHom.mem_ker.2 ((D.residueHom_apply Q k).symm.trans hk))).eq y
    rw [Subgroup.coe_inclusion, mul_apply_eq_comp, mul_apply_eq_comp, hy.2 k hk] at h
    exact h
  let Ψ : Module.End R (D.formsOfLevel Q) := Ψ₀.restrict hmaps
  refine ⟨u, Ψ, fun y g ↦ hΨ₀ y g, ?_⟩
  -- lift each `ψ d` to `K_S` and compare with the identity of `Ψ₀`
  choose lift hlift using fun d ↦ D.residueHom_surjective Q hQ (ψ d)
  have h := hsum (fun d ↦ Subgroup.inclusion D.awayLevel_le (lift d))
    fun d ↦ (D.residueHom_apply Q _).symm.trans (hlift d)
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  have hy := LinearMap.congr_fun h (y : coindV _ _)
  rw [LinearMap.sum_apply, natCast_apply_eq_smul] at hy
  rw [LinearMap.sum_apply, Submodule.coe_sum, natCast_apply_eq_smul, Submodule.coe_smul_of_tower,
    ← hy]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show ψ d⁻¹ = D.residueHom Q (lift d)⁻¹ by rw [map_inv, map_inv, hlift], ← hlift d]
  simp only [mul_apply_eq_comp, coe_residueRep_residueHom_apply, Ψ, LinearMap.restrict_apply,
    Subgroup.coe_inclusion, Subgroup.coe_inv]

end BaseLevel

end FramedHermitianSpace

end TauCeti
