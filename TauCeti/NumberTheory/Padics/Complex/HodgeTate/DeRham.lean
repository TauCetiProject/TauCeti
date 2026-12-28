/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Weight.Multiplicity
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Weight.Vector
public import TauCeti.RepresentationTheory.PeriodRing.HodgeFiltration
public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
public import TauCeti.RingTheory.Perfectoid.BDeRham.PadicComplex
import TauCeti.LinearAlgebra.Basis.SpanExtend
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Invariants

/-!
# De Rham representations are Hodge–Tate

A representation `V` of a group `Γ` over `ℚ_p`, with a homomorphism
`j : Γ → Gal(PadicAlgCl p / ℚ_p)`, is *de Rham* if the comparison map
`B_dR ⊗ D_dR(V) → B_dR ⊗ V` is surjective, where `D_dR(V) = (B_dR ⊗ V)^Γ`. Here `V` need not be
finite-dimensional, and `B_dR = BDeRham 𝓞_ℂ_[p] p`.
We prove that such representations are Hodge–Tate, by applying the results of
`TauCeti.RepresentationTheory.PeriodRing.HodgeFiltration` to the discrete valuation ring `B_dR⁺`,
its uniformizer `t = log [ε]` and its residue map `θ : B_dR⁺ → ℂ_p`.

* If the image of `j` is a neighbourhood of `1` and `V` has coefficients in a `ℚ_p`-algebra `E`,
  then for every label `E → ℂ_p` the space `ℂ_p ⊗[E] V` is spanned by the projections of the
  Hodge–Tate vectors of `ℂ_p ⊗[ℚ_p] V`
  (`PadicComplex.iSup_span_image_hodgeTateVectors_eq_top`).
* For `Γ = Gal(PadicAlgCl p / L)` with `L` finite over `ℚ_p`, the symbol is an isomorphism from the
  graded piece `grⁱ D_dR(V)` to `(ℂ_p(i) ⊗ V)^Γ` (`PadicComplex.deRhamGradedEquiv`).
* If moreover `V` is finite-dimensional, then `ℂ_p ⊗ V` has a basis of eigenvectors for powers of
  the cyclotomic character (`PadicComplex.exists_basis_periodAction_eq_twist_smul`), `V` has
  `dim V` Hodge–Tate jumps (`PadicComplex.exists_hasHodgeTateJumps_card_eq`), and the multiplicity
  of the jump `i` is `dim_L grⁱ D_dR(V)`
  (`PadicComplex.finrank_hodgeFiltration_graded_eq_hodgeTateJump`).

## Conventions

The cyclotomic character `χ` has Hodge–Tate weight `1`. A vector `y` of `ℂ_p ⊗ V` has weight `m` if
`g y = χ(g)ᵐ y`. It is then an invariant of the twist `ℂ_p(-m) ⊗ V`, and it is the symbol of an
element of `Fil⁻ᵐ D_dR(V)`. The integer `u` in `PadicComplex.hodgeTateVectors j ρ u` and in
`PadicComplex.hodgeTateJump` is the filtration index `-m`, not the weight `m`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §§2 and 6.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, <https://arxiv.org/abs/1009.0785>, §2.4.
-/

public section

open Filter Module Representation TauCeti TauCeti.PadicComplexInt TensorProduct Topology

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

local notation "O" => 𝓞_ℂ_[p]

section Character

variable {Γ : Type*} [Group Γ] (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))

/-- The `ℚ_p`-valued cyclotomic character of `Γ` along `j`. -/
private noncomputable def cyc : Γ →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp (GaloisRep.cyclotomicCharacterComp j)

private theorem algebraMap_cyc_zpow (g : Γ) (i : ℤ) :
    algebraMap ℚ_[p] ℂ_[p] ((cyc j ^ i) g : ℚ_[p]ˣ) = twist i (j g).toRingEquiv := by
  rw [pow_apply, cyc, MonoidHom.comp_apply, ← map_zpow, twist_def,
    GaloisRep.cyclotomicCharacterComp_apply]
  rfl

private theorem smul_bDeRhamLogarithm_eq_cyc {ε : PreTilt O p} (hε : ε.untilt = 1) (g : Γ) :
    j g • PreTilt.bDeRhamLogarithm ε hε =
      (cyc j g : ℚ_[p]) • PreTilt.bDeRhamLogarithm ε hε := by
  rw [smul_bDeRhamLogarithm, PadicAlgCl.toBDeRhamPlus_padic, Algebra.smul_def, cyc,
    MonoidHom.comp_apply, GaloisRep.cyclotomicCharacterComp_apply]
  rfl

end Character

section Residue

variable {L : Type*} [Field L] [Algebra ℚ_[p] L] [Algebra L (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] L (PadicAlgCl p)]

private theorem surjective_bDeRhamPlusResidueAlgHom :
    Function.Surjective (PadicAlgCl.bDeRhamPlusResidueAlgHom p) := fun x ↦ by
  simpa only [PadicAlgCl.bDeRhamPlusResidueAlgHom_apply] using
    surjective_bDeRhamPlusResidue_of_isAlgClosed p ℂ_[p] O x

private theorem ker_bDeRhamPlusResidueAlgHom {ε : PreTilt O p} (hε : ε.IsPrimitiveRootSystem) :
    RingHom.ker (PadicAlgCl.bDeRhamPlusResidueAlgHom p : BDeRhamPlus O p →+* ℂ_[p]) =
      Ideal.span {PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one} :=
  (IsLocalRing.ker_eq_maximalIdeal _ surjective_bDeRhamPlusResidueAlgHom).trans
    (irreducible_bDeRhamLogarithm hε).maximalIdeal_eq

private theorem bDeRhamPlusResidueAlgHom_smul (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p)
    (x : BDeRhamPlus O p) : PadicAlgCl.bDeRhamPlusResidueAlgHom p (g • x) =
      g • PadicAlgCl.bDeRhamPlusResidueAlgHom p x := by
  simp only [PadicAlgCl.bDeRhamPlusResidueAlgHom_apply,
    PadicComplexInt.bDeRhamPlusResidue_smul]

omit [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] L (PadicAlgCl p)] in
/-- If `g` fixes a subfield `M` of `PadicAlgCl p`, then its action on a `PadicAlgCl p`-algebra `X`,
compatible with the one on `PadicAlgCl p`, commutes with the scalars in `M`. -/
private theorem smul_smul_comm_of_apply_eq {M : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {X : Type*} [CommRing X] [Algebra (PadicAlgCl p) X]
    [MulSemiringAction (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) X] {g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p}
    (hX : ∀ a : PadicAlgCl p, g • algebraMap (PadicAlgCl p) X a = algebraMap _ X (g a))
    (hg : ∀ a : M, g a = a) (a : M) (x : X) : g • a • x = a • g • x := by
  rw [← algebraMap_smul (PadicAlgCl p) a x, ← algebraMap_smul (PadicAlgCl p) a (g • x),
    Algebra.smul_def, Algebra.smul_def, smul_mul', hX, IntermediateField.algebraMap_apply, hg]

private theorem smul_algebraMap_bDeRham (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (a : PadicAlgCl p) :
    g • algebraMap (PadicAlgCl p) (BDeRham O p) a = algebraMap _ _ (g a) := by
  rw [IsScalarTower.algebraMap_apply _ (BDeRhamPlus O p), IsScalarTower.algebraMap_apply _
    (BDeRhamPlus O p) _ (g a), BDeRham.smul_algebraMap_eq_algebraMap_smul,
    PadicAlgCl.algebraMap_bDeRhamPlus, PadicAlgCl.smul_toBDeRhamPlus,
    PadicAlgCl.algebraMap_bDeRhamPlus]

private theorem smul_algebraMap_padicComplex (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p)
    (a : PadicAlgCl p) : g • algebraMap (PadicAlgCl p) ℂ_[p] a = algebraMap _ _ (g a) :=
  UniformSpace.Completion.algEquiv_smul_coe g a

end Residue

section Spanning

variable {Γ E V : Type*} [Group Γ] [CommSemiring E] [Algebra ℚ_[p] E] [Algebra E ℂ_[p]]
  [IsScalarTower ℚ_[p] E ℂ_[p]] [AddCommGroup V] [Module E V] [Module ℚ_[p] V]
  [IsScalarTower ℚ_[p] E V] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- **De Rham representations are Hodge–Tate, for every label.** Let
`j : Γ → Gal(PadicAlgCl p / ℚ_p)` have image a neighbourhood of `1`, and let `ρ` be a representation
of `Γ` over a `ℚ_p`-algebra `E` which is de Rham as a representation over `ℚ_p`. For every label
`E → ℂ_p`, the space `ℂ_p ⊗[E] V` is spanned by the projections of the vectors `y` of `ℂ_p ⊗[ℚ_p] V`
with `g y = χ(g)ᵐ y` for `g` near `1`, for varying `m`. With `χ` of Hodge–Tate weight `1`, these are
the vectors of weight `m`, and their index in `hodgeTateVectors` is the filtration index `-m`. -/
theorem iSup_span_image_hodgeTateVectors_eq_top (hj : Set.range j ∈ 𝓝 1)
    (ρ : Representation E Γ V)
    (hρ : letI := MulSemiringAction.compHom (BDeRham O p) j
      letI : SMulCommClass Γ ℚ_[p] (BDeRham O p) := SMul.comp.smulCommClass j
      Function.Surjective ((ρ.restrictScalars ℚ_[p]).periodComparison (BDeRham O p) ℚ_[p])) :
    ⨆ m : ℤ, Submodule.span ℂ_[p] (mapOfCompatibleSMul E ℚ_[p] ℂ_[p] ℂ_[p] V ''
      hodgeTateVectors j (ρ.restrictScalars ℚ_[p]) (-m)) = ⊤ := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  let L := IntermediateField.fixedField j.range
  let := MulSemiringAction.compHom (BDeRham O p) j
  let := MulSemiringAction.compHom (BDeRhamPlus O p) j
  let := MulSemiringAction.compHom ℂ_[p] j
  have : SMulCommClass Γ ℚ_[p] (BDeRham O p) := SMul.comp.smulCommClass j
  have : SMulCommClass Γ ℚ_[p] (BDeRhamPlus O p) := SMul.comp.smulCommClass j
  have : SMulCommClass Γ ℚ_[p] ℂ_[p] := SMul.comp.smulCommClass j
  have : SMulDistribClass Γ (BDeRhamPlus O p) (BDeRham O p) :=
    ⟨fun g ↦ (BDeRham.instSMulDistribClass p).smul_distrib_smul (j g)⟩
  have hfix (g : Γ) (a : L) : j g a = a :=
    (IntermediateField.mem_fixedField_iff _ _).mp a.property (j g) ⟨g, rfl⟩
  have : SMulCommClass Γ L (BDeRham O p) :=
    ⟨fun g ↦ smul_smul_comm_of_apply_eq (smul_algebraMap_bDeRham (j g)) (hfix g)⟩
  have : SMulCommClass Γ L ℂ_[p] :=
    ⟨fun g ↦ smul_smul_comm_of_apply_eq (X := ℂ_[p]) (smul_algebraMap_padicComplex (j g))
      (hfix g)⟩
  have h := iSup_labeledPeriodSpace_eq_top ρ (C := ℂ_[p]) (irreducible_bDeRhamLogarithm hε)
    (θ := (PadicAlgCl.bDeRhamPlusResidueAlgHom p).restrictScalars L)
    (fun g a ↦ (bDeRhamPlusResidueAlgHom_smul (j g) a).symm)
    (smul_bDeRhamLogarithm_eq_cyc j hε.untilt_eq_one)
    (fun S x hx ↦ by
      obtain ⟨a, ha, h⟩ := exists_sub_algebraMap_mem_of_forall_smul_bDeRham_sub_mem j hj S hx
      exact ⟨⟨a, ha⟩, h⟩)
    ((periodComparison_surjective_iff_of_scalars _ _ _ L).mp hρ)
  refine eq_top_iff.mpr (h.ge.trans (iSup_mono fun m ↦ ?_))
  refine (labeledPeriodSpace_le_iff _ _ _ _).mpr fun x hx ↦
    Submodule.subset_span ⟨x, mem_hodgeTateVectors.mpr (Eventually.of_forall fun g ↦ ?_), rfl⟩
  rw [neg_neg, ← algebraMap_cyc_zpow, algebraMap_smul]
  exact ((ρ.restrictScalars ℚ_[p]).periodAction_apply g x).symm.trans (hx g)

end Spanning

section Graded

variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)} {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] {ρ : Representation ℚ_[p] (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) V}

private theorem smulCommClass_padicComplex :
    SMulCommClass (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) L ℂ_[p] :=
  ⟨fun g ↦ smul_smul_comm_of_apply_eq (X := ℂ_[p]) (smul_algebraMap_padicComplex g) g.commutes⟩

variable (ρ) in
/-- The invariants of the twist of `ℂ_p ⊗ V` by `χⁱ`, taken after twisting `V`, are the twisted
invariants `hodgeTateTwistInvariants` of the semilinear representation `ℂ_p ⊗ V`. -/
private noncomputable def periodInvariantsCharTwistEquiv (i : ℤ) :
    letI : SMulCommClass (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) L ℂ_[p] := smulCommClass_padicComplex
    (ρ.charTwist (cyc (AlgEquiv.restrictScalarsHom ℚ_[p]) ^ i)).periodInvariants ℂ_[p] L ≃ₗ[L]
      hodgeTateTwistInvariants L (fun g ↦ (ρ.periodAction ℂ_[p] g).toAddMonoidHom)
        ρ.periodAction_smul i :=
  letI : SMulCommClass (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) L ℂ_[p] := smulCommClass_padicComplex
  have h (x : ℂ_[p] ⊗[ℚ_[p]] V) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) :
      (ρ.charTwist (cyc (AlgEquiv.restrictScalarsHom ℚ_[p]) ^ i)).periodAction ℂ_[p] g x =
        twist i g.toRingEquiv • ρ.periodAction ℂ_[p] g x := by
    rw [periodAction_charTwist, ← algebraMap_smul ℂ_[p], algebraMap_cyc_zpow]
    rfl
  { toFun x := ⟨(RestrictScalars.addEquiv L (PadicAlgCl p) _).symm x,
      mem_hodgeTateTwistInvariants.mpr fun g ↦ by
        rw [AddEquiv.apply_symm_apply]
        exact (h x g).symm.trans ((mem_periodInvariants_iff _).mp x.property g)⟩
    invFun x := ⟨RestrictScalars.addEquiv L (PadicAlgCl p) _ x,
      (mem_periodInvariants_iff _).mpr fun g ↦
        (h _ g).trans (mem_hodgeTateTwistInvariants.mp x.property g)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := rfl
    right_inv _ := rfl }

private theorem smul_bDeRhamLogarithm_eq_cyc_restrictScalarsHom {ε : PreTilt O p}
    (hε : ε.untilt = 1) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) :
    g • PreTilt.bDeRhamLogarithm ε hε =
      (cyc (AlgEquiv.restrictScalarsHom ℚ_[p]) g : ℚ_[p]) • PreTilt.bDeRhamLogarithm ε hε :=
  (restrictScalars_smul_bDeRhamPlus (K := ℚ_[p]) g _).symm.trans
    (smul_bDeRhamLogarithm_eq_cyc (AlgEquiv.restrictScalarsHom ℚ_[p]) hε g)

variable [FiniteDimensional ℚ_[p] L]

variable (ρ) in
/-- **The graded pieces of `D_dR`.** Let `L` be finite over `ℚ_p` and `Γ = Gal(PadicAlgCl p / L)`.
For a de Rham representation `V` of `Γ`, the symbol `d ↦ θ(t⁻ⁱ d)` with respect to `t = log [ε]` is
an isomorphism `grⁱ D_dR(V) ≃ (ℂ_p(i) ⊗ V)^Γ`. The right side consists of the vectors on which `Γ`
acts through `χ⁻ⁱ`, that is, of the vectors of Hodge–Tate weight `-i` when `χ` has weight `1`. -/
noncomputable def deRhamGradedEquiv {ε : PreTilt O p} (hε : ε.IsPrimitiveRootSystem)
    (hρ : Function.Surjective (ρ.periodComparison (BDeRham O p) ℚ_[p])) (i : ℤ) :
    (ρ.hodgeFiltration L (BDeRham O p) (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) i ⧸
      (ρ.hodgeFiltration L (BDeRham O p)
        (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) (i + 1)).comap
          (ρ.hodgeFiltration L (BDeRham O p)
            (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) i).subtype) ≃ₗ[L]
      hodgeTateTwistInvariants L (fun g ↦ (ρ.periodAction ℂ_[p] g).toAddMonoidHom)
        ρ.periodAction_smul i :=
  letI : SMulCommClass (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) L ℂ_[p] := smulCommClass_padicComplex
  (hodgeGradedEquiv ρ (irreducible_bDeRhamLogarithm hε).ne_zero
    (θ := (PadicAlgCl.bDeRhamPlusResidueAlgHom p).restrictScalars L)
    (ker_bDeRhamPlusResidueAlgHom hε) surjective_bDeRhamPlusResidueAlgHom
    (fun g a ↦ (bDeRhamPlusResidueAlgHom_smul g a).symm)
    (χ := cyc (AlgEquiv.restrictScalarsHom ℚ_[p]))
    (smul_bDeRhamLogarithm_eq_cyc_restrictScalarsHom hε.untilt_eq_one)
    (fun S _ hx ↦ exists_sub_algebraMap_mem_of_forall_smul_bDeRham_sub_mem_of_finiteDimensional
      S hx) ((periodComparison_surjective_iff_of_scalars _ _ _ L).mp hρ) i).trans
    (periodInvariantsCharTwistEquiv ρ i)

/-- `deRhamGradedEquiv` sends the class of `d ∈ Filⁱ D_dR(V)` to its symbol. -/
@[simp]
theorem addEquiv_deRhamGradedEquiv_mk {ε : PreTilt O p} (hε : ε.IsPrimitiveRootSystem)
    (hρ : Function.Surjective (ρ.periodComparison (BDeRham O p) ℚ_[p])) {i : ℤ}
    (d : ρ.hodgeFiltration L (BDeRham O p) (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) i) :
    RestrictScalars.addEquiv L (PadicAlgCl p) (ℂ_[p] ⊗[ℚ_[p]] V)
        (deRhamGradedEquiv ρ hε hρ i (Submodule.Quotient.mk d)) =
      ρ.hodgeSymbol ((PadicAlgCl.bDeRhamPlusResidueAlgHom p).restrictScalars L)
        (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) i d :=
  letI : SMulCommClass (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) L ℂ_[p] := smulCommClass_padicComplex
  coe_hodgeGradedEquiv_mk ..

variable [FiniteDimensional ℚ_[p] V]

/-- **De Rham representations are Hodge–Tate.** For a finite-dimensional de Rham representation `V`
of `Gal(PadicAlgCl p / L)`, with `L` finite over `ℚ_p`, the space `ℂ_p ⊗ V` has a basis of vectors
`e i` with `g (e i) = χ(g) ^ (-k i) (e i)`. The integers `k i` are filtration indices, and the
Hodge–Tate weights are the `-k i` when `χ` has weight `1`. -/
theorem exists_basis_periodAction_eq_twist_smul
    (hρ : Function.Surjective (ρ.periodComparison (BDeRham O p) ℚ_[p])) :
    ∃ (e : Basis (Fin (finrank ℚ_[p] V)) ℂ_[p] (ℂ_[p] ⊗[ℚ_[p]] V))
      (k : Fin (finrank ℚ_[p] V) → ℤ), ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) i,
        ρ.periodAction ℂ_[p] g (e i) = twist (-k i) g.toRingEquiv • e i := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  have : SMulCommClass (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) L ℂ_[p] := smulCommClass_padicComplex
  have h := iSup_span_periodInvariants_charTwist_eq_top ρ
    (θ := (PadicAlgCl.bDeRhamPlusResidueAlgHom p).restrictScalars L)
    (fun g a ↦ (bDeRhamPlusResidueAlgHom_smul g a).symm)
    (smul_bDeRhamLogarithm_eq_cyc_restrictScalarsHom hε.untilt_eq_one)
    (fun S _ hx ↦ exists_sub_algebraMap_mem_of_forall_smul_bDeRham_sub_mem_of_finiteDimensional
      S hx) ((periodComparison_surjective_iff_of_scalars _ _ _ L).mp hρ)
    (irreducible_bDeRhamLogarithm hε)
  rw [← Submodule.span_iUnion] at h
  obtain ⟨e, he⟩ := ((finBasis ℚ_[p] V).baseChange ℂ_[p]).exists_forall_mem_of_span_eq_top h
  choose k hk using fun i ↦ Set.mem_iUnion.mp (he i)
  refine ⟨e, k, fun g i ↦ ?_⟩
  have h := (mem_periodInvariants_iff _).mp (hk i) g
  rw [periodAction_charTwist, ← algebraMap_smul ℂ_[p], algebraMap_cyc_zpow] at h
  conv_rhs => rw [← h]
  rw [smul_smul]
  exact (one_smul ℂ_[p] _).symm.trans (congrArg (· • _) (twist_neg_mul_twist (k i) _).symm)

/-- A finite-dimensional de Rham representation `V` of `Gal(PadicAlgCl p / L)`, with `L` finite over
`ℚ_p`, has exactly `dim V` Hodge–Tate jumps, counted with multiplicity. -/
theorem exists_hasHodgeTateJumps_card_eq
    (hρ : Function.Surjective (ρ.periodComparison (BDeRham O p) ℚ_[p])) :
    ∃ J : Multiset ℤ, J.card = finrank ℚ_[p] V ∧
      HasHodgeTateJumps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ (algebraMap ℚ_[p] ℂ_[p]) J := by
  obtain ⟨e, k, he⟩ := exists_basis_periodAction_eq_twist_smul hρ
  exact ⟨Finset.univ.val.map k, by simp, hasHodgeTateJumps_of_hodgeTateBasis L
    (fun g ↦ (ρ.periodAction ℂ_[p] g).toAddMonoidHom) ρ.periodAction_smul e he
    (TensorProduct.mkSemilinear ℚ_[p] ℂ_[p]) (fun g x ↦ by simp)
    (bijective_lcompₛₗ_mkSemilinear ℚ_[p] ℂ_[p])⟩

/-- **Hodge–Tate multiplicities from `D_dR`.** For a finite-dimensional de Rham representation `V`
of `Gal(PadicAlgCl p / L)`, with `L` finite over `ℚ_p`, the multiplicity of the Hodge–Tate jump `i`
is the dimension of `grⁱ D_dR(V)`. So the Hodge–Tate weight `m` has multiplicity
`dim_L gr⁻ᵐ D_dR(V)` when `χ` has weight `1`. The filtration is computed with any uniformizer of
`B_dR⁺`. -/
theorem finrank_hodgeFiltration_graded_eq_hodgeTateJump {ϖ : BDeRhamPlus O p}
    (hϖ : Irreducible ϖ) (hρ : Function.Surjective (ρ.periodComparison (BDeRham O p) ℚ_[p]))
    (i : ℤ) :
    finrank L (ρ.hodgeFiltration L (BDeRham O p) ϖ i ⧸
      (ρ.hodgeFiltration L (BDeRham O p) ϖ (i + 1)).comap
        (ρ.hodgeFiltration L (BDeRham O p) ϖ i).subtype) =
      hodgeTateJump (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ (algebraMap ℚ_[p] ℂ_[p]) i := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  obtain ⟨e, k, he⟩ := exists_basis_periodAction_eq_twist_smul hρ
  rw [hodgeFiltration_eq_of_irreducible ρ hϖ (irreducible_bDeRhamLogarithm hε),
    (deRhamGradedEquiv ρ hε hρ i).finrank_eq]
  exact (hodgeTateJump_eq_finrank_hodgeTateTwistInvariants L
    (fun g ↦ (ρ.periodAction ℂ_[p] g).toAddMonoidHom) ρ.periodAction_smul e he
    (TensorProduct.mkSemilinear ℚ_[p] ℂ_[p]) (fun g x ↦ by simp)
    (bijective_lcompₛₗ_mkSemilinear ℚ_[p] ℂ_[p]) i).symm

end Graded

end PadicComplex
