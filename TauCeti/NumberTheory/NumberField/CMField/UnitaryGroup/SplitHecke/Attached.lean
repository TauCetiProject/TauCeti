/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.LocalConditions
public import TauCeti.RepresentationTheory.Iwahori.Parahoric.LineEigenspace
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Exponent
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Isotypic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.LocalRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.ProductLabel
public import TauCeti.NumberTheory.NumberField.CMType.WeightJumps
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Hypotheses on the Galois representations attached to unitary eigenforms

Let `E` be a CM field with CM type `Φ`, `ℓ` a prime and `ι : ℂ ≃+* ℚ_ℓᵃˡᵍ`. The algebraic modular
forms of weight `(κ, e)` on the standard definite unitary space of rank `n` form a representation
of `G_f` (`TauCeti.GaloisRep.formsRep`). This file states, as one proposition
`TauCeti.GaloisRep.AttachedHypotheses Φ ι`, the three results on `ℓ`-adic Galois representations
attached to split Hecke eigenforms in these spaces that the congruence argument uses:

* `sphericalCompat`: every split Hecke eigenform has an attached representation, and every
  representation attached to it satisfies the local conditions `IsCompatibleAt` at the places
  where the form is spherical (unramified or crystalline, Hodge–Tate jumps of the weight, Hecke
  polynomial killing Frobenius);
* `isLabelledAt`: at a split place where the form has a product label
  (`Representation.HasSplitProductLabelAt`), the representation is of finite type, has the jumps
  of the weight, and inertia acts through the tame characters given by the label;
* `hecke_eq_frob`: at a split place `w ∤ ℓ`, on the line-parahoric eigenspace, the Hecke operator of
  `diag (ϖ, 1, …, 1)` acts as Frobenius does on the image of an inertia element minus `1`.

A fourth result, that the chosen representation `isotypicGalRep ι t` of a split isotypic space
holding a nonzero form is attached to its Hecke polynomials, follows from the first
(`TauCeti.GaloisRep.AttachedHypotheses.isAttached_isotypicGalRep`).

The proposition is a hypothesis of the congruence results; its proof, through theta lifts, base
change and local-global compatibility, is a separate development.

## Main definitions

* `TauCeti.GaloisRep.formsRep Φ n κ e`: algebraic modular forms of weight `(κ, e)` in rank `n`.
* `TauCeti.GaloisRep.sphericalVectorsAt ρ w`: the vectors fixed by the integral elements of `G_f`
  supported at `w` and its conjugate.
* `TauCeti.GaloisRep.IsCompatibleAt ι ρ φ J w r A`: the local conditions on `r` at `A` over `w`.
* `TauCeti.GaloisRep.IsLabelledAt ι w A T f Pr c`: inertia at `A` acts through the tame
  characters of level `f` given by the roots of `c`.
* `TauCeti.GaloisRep.AdicGaloisRep ℓ E n`: continuous representations of `Gal(Eᵃˡᵍ/E)` on
  `(ℚ_ℓᵃˡᵍ)ⁿ`.
* `TauCeti.GaloisRep.AttachedHypotheses Φ ι`: the three results above.
* `TauCeti.GaloisRep.isotypicGalRep ι t`: a chosen representation attached to the Hecke
  polynomials of eigenvalue system `t`.

## References

Adapted from `New.GaloisRep.IsCompatibleAt` and `New.GaloisRep.SphericalCompat` in
`src/Lib/GaloisRep/Main/AttachedRepresentations.lean`, `New.GaloisRep.sphericalCompat_std`,
`New.Patching.Isotypic.galRep` and `New.Patching.Isotypic.attached_galRep` in
`src/Lib/GaloisRep/Main/AllRanks.lean`, `New.GaloisRep.IsLabelledAt` and
`New.GaloisRep.Attached.isLabelledAt` in `src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean`,
and `New.Patching.hecke_eq_frob_on_parahoricEigenspace` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There these are
theorems; here they are the fields of a proposition. The local Artin map is main's
`PadicAlgCl.geometricArtinMapAt` at a `p`-adic embedding, the tame exponents are main's
`PadicAlgCl.IsTameExponentAt`, and the result on the parahoric eigenspace is stated for every
representation attached to the isotypic space rather than for the chosen one.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Polynomial TauCeti.finiteAdelicUnitaryGroup
open IsLocalRing (ResidueField)

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)

/-- The algebraic modular forms of weight `(κ, e)` on the standard definite space of rank `n`, as a
representation of `G_f` by right translation. -/
abbrev formsRep (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) :=
  ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
    (Φ.columnWeightRep n κ e)).toRepresentation

variable {n : ℕ} {W : Type*} [AddCommMonoid W] [Module ℂ W]

/-- The vectors **spherical at `w`**: those fixed by the integral elements of `G_f` supported at `w`
and its conjugate. -/
def sphericalVectorsAt (ρ : Representation ℂ (finiteAdelicUnitaryGroup E (Fin n)) W)
    (w : HeightOneSpectrum (𝓞 E)) : Submodule ℂ W :=
  Representation.weightSpace (ρ.comp (integralAdelicUnitaryGroup E (Fin n) ⊓
    supportedOn E (Fin n) {w, w.conjPlace}).subtype) 1

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

/-- The **local conditions** at a place `A` of `Ω = Eᵃˡᵍ` over `w`, for a vector `φ` of `ρ`,
multisets of jumps `J` and a representation `r` of `Gal(Ω/E)`: `r` is good at `A`, has the jumps
`J` at `A`, and, if `w` is split and `φ` has Hecke polynomial `Q` at `w`, `ι Q` kills `r` at
every geometric Frobenius element `s` at `A`. -/
def IsCompatibleAt (ρ : Representation ℂ (finiteAdelicUnitaryGroup E (Fin n)) W) (φ : W)
    (J : (E →+* ℂ) → Multiset ℤ) (w : HeightOneSpectrum (𝓞 E))
    (r : Representation (PadicAlgCl ℓ) (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
      (Fin n → PadicAlgCl ℓ))
    (A : ValuationSubring (AlgebraicClosure E)) : Prop :=
  IsGoodAt E r A ∧ HasJumpsAt E r A ι J ∧
    ∀ (hw : w.conjPlace ≠ w) (Q : ℂ[X]), ρ.HasSplitHeckePolynomialAt w hw φ Q →
      ∀ s : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E,
        A.IsFrob (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (Nat.card (𝓞 E ⧸ w.asIdeal)) s⁻¹ →
          PolyKillsAt E r A s (Q.map ι.toRingHom)

/-- Inertia at `A` acts through the tame characters of level `f` given by the roots of `c`: for
every `p`-adic embedding `e` of `Eᵃˡᵍ` inducing `A`, whenever `s` has tame exponent `a` at level
`q ^ f - 1` (`q` the order of the residue field at `w`), `Pr` holds for `s` and the polynomial
`∏ x, (X - ι ((T ^ a) x))` over the roots `x` of `c` in `F`. -/
def IsLabelledAt (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring (AlgebraicClosure E))
    {F : Type*} [Field F] [Algebra (ResidueField (w.adicCompletionIntegers E)) F]
    (T : MulChar F ℂ) (f : ℕ)
    (Pr : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) → (PadicAlgCl ℓ)[X] → Prop)
    (c : (ResidueField (w.adicCompletionIntegers E))[X]) : Prop :=
  letI : Algebra (𝓞 E) F := ((algebraMap _ F).comp ((IsLocalRing.residue _).comp
    (algebraMap (𝓞 E) (w.adicCompletionIntegers E)))).toAlgebra
  ∀ (p : ℕ) [Fact p.Prime] (e : AlgebraicClosure E →+* PadicAlgCl p),
    (PadicAlgCl.integerValuationSubring p).comap e = A →
      ∀ (hm : (Nat.card (𝓞 E ⧸ w.asIdeal) ^ f - 1).Coprime p) (s) (a : ℕ),
        PadicAlgCl.IsTameExponentAt E e hm T a s →
          Pr s ((c.aroots F).map fun x ↦ X - C (ι ((T ^ a) x))).prod

variable (ℓ) in
/-- The `ℓ`-adic representations of `Gal(Eᵃˡᵍ/E)` of rank `n`. -/
abbrev AdicGaloisRep (E : Type*) [Field E] (n : ℕ) :=
  ContinuousRep (Field.absoluteGaloisGroup E) (PadicAlgCl ℓ) (Fin n → PadicAlgCl ℓ)

/-- The **hypotheses on attached Galois representations** for the CM type `Φ` and the isomorphism
`ι : ℂ ≃ PadicAlgCl ℓ`, the results on Galois representations attached to eigenforms on definite
unitary groups that the congruence argument uses. -/
structure AttachedHypotheses : Prop where
  /-- Every split Hecke eigenform `φ` of weight `(κ, e)` on the standard definite space of rank
  `n ≥ 1` with Hecke polynomials `P` has an attached representation; and if `φ` is spherical at
  `w`, every representation attached to `P` satisfies `IsCompatibleAt` with the jumps of
  `(κ, e)` at every place of `Eᵃˡᵍ` over `w`. -/
  sphericalCompat (n : ℕ) [NeZero n] (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
      (φ : ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
        (Φ.columnWeightRep n κ e)).toSubmodule) (P : HeightOneSpectrum (𝓞 E) → ℂ[X]) :
      (formsRep Φ n κ e).IsSplitHeckeEigenform φ P →
        (∃ r : AdicGaloisRep ℓ E n, r.IsAttached (fun w ↦ (P w).map ι.toRingHom) id) ∧
        ∀ r : AdicGaloisRep ℓ E n, r.IsAttached (fun w ↦ (P w).map ι.toRingHom) id →
          ∀ w : HeightOneSpectrum (𝓞 E), φ ∈ sphericalVectorsAt (formsRep Φ n κ e) w →
            ∀ A : ValuationSubring (AlgebraicClosure E), A.LiesOver w →
              IsCompatibleAt ι (formsRep Φ n κ e) φ (Φ.weightJumps (columnEmbeddingWeight n κ e)) w
                r.toRepresentation A
  /-- Let `r` be attached to the Hecke polynomials `P` of a split Hecke eigenform `φ` of weight
  `(κ, e)`, with the product label `(d, c, x, t)` at the split place `w` for a character `T` of an
  algebraically closed field `F`, and let `A` lie over `w`. Then `r` is of finite type at `A`, has
  the jumps of `(κ, e)` at `A`, and inertia at `A` acts through the tame characters of level `d!`
  given by the roots of `c * ∏ l, (X - x l) ^ t l`. -/
  isLabelledAt (n : ℕ) [NeZero n] (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
      (φ : ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
        (Φ.columnWeightRep n κ e)).toSubmodule) (P : HeightOneSpectrum (𝓞 E) → ℂ[X])
      (r : AdicGaloisRep ℓ E n) (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) (F : Type)
      [Field F] [IsAlgClosed F] [Algebra (ResidueField (w.adicCompletionIntegers E)) F]
      (T : MulChar F ℂ) {s : ℕ} (d : ℕ) (c : (ResidueField (w.adicCompletionIntegers E))[X])
      (x : Fin s → (ResidueField (w.adicCompletionIntegers E))ˣ) (t : Fin s → ℕ)
      (A : ValuationSubring (AlgebraicClosure E)) :
      (formsRep Φ n κ e).IsSplitHeckeEigenform φ P →
        r.IsAttached (fun w ↦ (P w).map ι.toRingHom) id → Function.Injective T →
          (formsRep Φ n κ e).HasSplitProductLabelAt w hw φ T d c x t → A.LiesOver w →
            IsFiniteTypeAt E r.toRepresentation A ∧
              HasJumpsAt E r.toRepresentation A ι (Φ.weightJumps (columnEmbeddingWeight n κ e)) ∧
              IsLabelledAt ι w A T d.factorial (PolyKillsAt E r.toRepresentation A)
                (c * ∏ l, (X - C (x l : ResidueField (w.adicCompletionIntegers E))) ^ t l)
  /-- Let `r` be attached to the Hecke polynomials of the split isotypic space of eigenvalues `t`
  in weight `(κ, e)` and rank `n + 1`, let `A` be the place of `Eᵃˡᵍ` of a `p`-adic embedding,
  over the split place `w ∤ ℓ`, and let `Art_A` send `ϖ` to `s`, with `s⁻¹` a Frobenius element,
  and `u` to `τ` in the inertia group. Let `y` in the isotypic space lie in the parahoric
  eigenspace of `χ` of the top left entry, with `χ u ≠ 0` and `χ u ^ (n + 1)! ≠ 1`. Let `U` be the
  Hecke operator of `diag (ϖ, 1, …, 1)` for the pro-`p` Iwahori subgroup, `F` the matrix of `r s`
  and `T` that of `r τ - 1`. Then `tr (T M) • G(U) y = tr (G(F) T M) • y` through `ι`, for every
  complex polynomial `G` and every matrix `M`. -/
  hecke_eq_frob (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
      (t : HeightOneSpectrum (𝓞 E) → Fin (n + 2) → ℂ) (r : AdicGaloisRep ℓ E (n + 1))
      (y : ((FramedHermitianSpace.standard E (Fin (n + 1))).algebraicModularForms
        (Φ.columnWeightRep (n + 1) κ e)).toSubmodule)
      (p : ℕ) [Fact p.Prime] (ε : AlgebraicClosure E →+* PadicAlgCl p)
      (hw : (RingHom.padicPrime (ε.comp (algebraMap E (AlgebraicClosure E))) p).conjPlace ≠
        RingHom.padicPrime (ε.comp (algebraMap E (AlgebraicClosure E))) p)
      (ϖ u : ((RingHom.padicPrime (ε.comp (algebraMap E (AlgebraicClosure E))) p).adicCompletion
        E)ˣ)
      (s τ : ((PadicAlgCl.integerValuationSubring p).comap ε).decompositionSubgroup E)
      (χ : (RingHom.padicPrime (ε.comp (algebraMap E (AlgebraicClosure E))) p).adicCompletion E →
        ℂ) (G : ℂ[X]) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl ℓ)) :
      r.IsAttached (fun w ↦
          (glnHeckePolynomial (n + 1) (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) (t w)).map ι.toRingHom)
          id →
        y ∈ (formsRep Φ (n + 1) κ e).splitIsotypicSpace t →
        PadicAlgCl.geometricArtinMapAt E ε ϖ = (s : TopologicalAbelianization _) →
        ((PadicAlgCl.integerValuationSubring p).comap ε).IsFrob
          (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
          (Nat.card (𝓞 E ⧸ (RingHom.padicPrime (ε.comp (algebraMap E _)) p).asIdeal))
          (s : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)⁻¹ →
        PadicAlgCl.geometricArtinMapAt E ε u = (τ : TopologicalAbelianization _) →
        (τ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ∈
          ((PadicAlgCl.integerValuationSubring p).comap ε).inertiaGroup
            (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →
        p ≠ ℓ → χ u ≠ 0 → χ u ^ (n + 1).factorial ≠ 1 →
        y ∈ Representation.lineParahoricEigenspace
            ((RingHom.padicPrime (ε.comp (algebraMap E (AlgebraicClosure E))) p
              ).adicCompletionIntegers E)
            ((formsRep Φ (n + 1) κ e).atSplitPlace _ hw) (fun g ↦ χ (g 0 0)) →
        let U := (formsRep Φ (n + 1) κ e).atSplitPlace _ hw |>.doubleCosetOperator
          (TauCeti.proIwahori ((RingHom.padicPrime (ε.comp (algebraMap E (AlgebraicClosure E))) p
            ).adicCompletionIntegers E) _ (n + 1))
          (Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle 0 ϖ))
        let Fr := LinearMap.toMatrix'
          (r.toRepresentation (s : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E))
        let T := LinearMap.toMatrix'
          (r.toRepresentation (τ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)) - 1
        ι.symm (T * M).trace • aeval U G y =
          ι.symm (aeval Fr (G.map ι.toRingHom) * T * M).trace • y

variable {n : ℕ}

/-- The **Galois representation of a split isotypic space** of eigenvalues `t` in rank `n`: a chosen
representation attached to its Hecke polynomials `w ↦ glnHeckePolynomial n q_w (t w)`, read through
`ι` (an unspecified one if there is none). -/
def isotypicGalRep (t : HeightOneSpectrum (𝓞 E) → Fin (n + 1) → ℂ) : AdicGaloisRep ℓ E n :=
  Classical.epsilon fun r : AdicGaloisRep ℓ E n ↦ r.IsAttached
    (fun w ↦ (glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) (t w)).map ι.toRingHom) id

variable {Φ ι}

/-- If a split isotypic space of eigenvalues `t` in weight `(κ, e)` and rank `n ≥ 1` holds a nonzero
form `φ`, then `isotypicGalRep ι t` is attached to its Hecke polynomials. -/
theorem AttachedHypotheses.isAttached_isotypicGalRep (h : AttachedHypotheses Φ ι) [NeZero n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {t : HeightOneSpectrum (𝓞 E) → Fin (n + 1) → ℂ}
    {φ : ((FramedHermitianSpace.standard E (Fin n)).algebraicModularForms
      (Φ.columnWeightRep n κ e)).toSubmodule}
    (hφ : φ ∈ (formsRep Φ n κ e).splitIsotypicSpace t) (hφ0 : φ ≠ 0) :
    (isotypicGalRep ι t).IsAttached
      (fun w ↦ (glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) (t w)).map ι.toRingHom) id :=
  Classical.epsilon_spec (h.sphericalCompat n κ e φ _
    (Representation.isSplitHeckeEigenform_of_mem_splitIsotypicSpace hφ hφ0)).1

end TauCeti.GaloisRep
