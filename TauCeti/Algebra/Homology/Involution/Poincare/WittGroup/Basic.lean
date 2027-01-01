/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.DimensionZero
public import TauCeti.Algebra.Homology.Involution.Poincare.Even
public import TauCeti.Algebra.Module.Involution.WittGroup.Even
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.Algebra.Homology.AddCommGrpCat.HomotopyCofiber
import TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber
import TauCeti.Algebra.Homology.ModuleCat.Single
import TauCeti.Algebra.Module.Projective.Complement

/-!
# The symmetric Witt group is the zeroth short symmetric L-group

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. Sending a nonsingular symmetric form `b` on a finitely generated
projective module `P` to the zero-dimensional symmetric Poincaré complex with `P` in degree `0`
gives a homomorphism from the symmetric Witt group `W(R; M)` to the short symmetric L-group
`L^short_0(R; M)`. This file proves that it is an isomorphism when `J` is invertible.

**Lagrangians are pairs.** If `N` is a Lagrangian of `b`, then the Poincaré complex of `b` is the
boundary of a Poincaré pair on the quotient map `P → P ⧸ N`. The symmetric structure of a complex
`C` lives on `DC`, where it is the inverse form of `b`. It vanishes on `D(P ⧸ N)`, and the relative
Poincaré condition says that it pairs `DN` nonsingularly with `D(P ⧸ N)`. This holds for every `J`,
and makes the homomorphism well defined.

**Boundaries are stably metabolic.** Conversely let `f : C ⟶ C'` be a Poincaré pair whose boundary
is the Poincaré complex of a form `b`. Here `C'` has terms in degrees `0` and `1`, so it need not
come from a quotient of `P`. Put `L = D(C'_0)` and `Q = D(C'_1)`, with differential `d : L → Q`. The
relative symmetric structure gives a symmetric pairing `ω` on `Q` and a pairing `s : Q → DL`, and
the equations of a relative cycle, together with the relative Poincaré condition, say that

`L → DP × (Q × DQ)`, `x ↦ (Df x, (d x, J (s(·)(x))))`

is the inclusion of a Lagrangian for the sum of the inverse form of `b` and the metabolic form of
`-ω`. So `b` becomes metabolic after adding a metabolic form. This uses that `Q` is reflexive and
that `L`, `Q` and their duals are finitely generated projective, which holds for invertible `J`. The
diagonal values of `ω` are values of the relative Wu class of the pair, so the metabolic form is
even if the pair is.

## Main definitions

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.toPoincareComplex`: the Poincaré complex of
  a form.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.toShortSymmetricLGroup`: the homomorphism
  `W(R; M) → L^short_0(R; M)`.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.equivShortSymmetricLGroup`: the isomorphism
  `W(R; M) ≃ L^short_0(R; M)` for an invertible coefficient.

## Main results

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.exists_isIsometric_toPoincareComplex`: if
  the second action of `J` identifies `R` with `End_R(M)`, every zero-dimensional Poincaré complex
  is isometric to that of a form.
* `TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.exists_boundary_eq_ofForm`: the Poincaré
  complex of a form with a Lagrangian is a boundary.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.exists_isMetabolic_orthogonalSum`: for
  an invertible coefficient, a form whose Poincaré complex is a boundary becomes metabolic after
  adding a metabolic form, which can be chosen to be even if the pair is even.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.toShortSymmetricLGroup_surjective` and
  `TauCeti.ModuleWithInvolution.SymmetricWittGroup.toShortSymmetricLGroup_injective`: for an
  invertible coefficient, the homomorphism is bijective.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §3, pp. 133–139.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19 and Remarks 1.2.20–1.2.21.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M}

namespace SymmetricPoincareComplex

/-! ### The Poincaré pair of a Lagrangian -/

section Lagrangian

variable {P : ModuleCat.{v} R} [Module.Finite R P] [Module.Projective R P]
  {b : P ≃ₗ[R] J.FormDual P} (hb : J.formTranspose b.toLinearMap = b.toLinearMap)

/-- **A form with a Lagrangian is a boundary.** If `b` has a Lagrangian, then the Poincaré complex
of `b` is the boundary of a Poincaré pair whose target is concentrated in degree `0`. -/
theorem exists_boundary_eq_ofForm {N : Submodule R P} (hN : IsLagrangian b.toLinearMap N) :
    ∃ X : J.SymmetricPoincarePair 0,
      X.boundary = ofForm P b hb ∧ ∀ i, i ≠ 0 → IsZero (X.complex.X i) := by
  -- The pair is on the quotient map `P → P ⧸ N`, placed in degree `0`.
  obtain ⟨U, hU⟩ := hN.isComplemented
  let r : P →ₗ[R] N := N.projectionOnto U hU
  have hr : r ∘ₗ N.subtype = LinearMap.id := by ext; simp [r]
  let Q : ModuleCat.{v} R := .of R (P ⧸ N)
  let π : P ⟶ Q := ModuleCat.ofHom N.mkQ
  have : Module.Projective R (P ⧸ N) := .quotient_of_isCompl hU
  let S := single (ModuleCat.{v} R) (down ℤ) 0
  obtain ⟨η, hη⟩ := (J.exists_homologyδ_eq_iff (J.formDualComplexMap (S.map π)) (m := 0 + 1) rfl
    (ofForm P b hb).form).2 <| by
      refine (homologyMap_ofForm_form hb π).trans ?_
      simp only [π, ModuleCat.hom_ofHom, hN.inverseForm_comp_formDualMap_mkQ]
      rw [singleFormClass_zero, map_zero]
  refine ⟨⟨ofForm P b hb, S.obj Q, fun i hi ↦ isZero_single_obj_X _ _ _ _ (by omega),
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, S.map π, η, hη, ?_⟩, rfl,
    fun i hi ↦ isZero_single_obj_X _ _ _ _ hi⟩
  -- The dual of `N → P → P ⧸ N`, in degree `0`, is split by the dual of `r`.
  let σ₀ : (ShortComplex.mk (ModuleCat.ofHom N.subtype) π
      (ModuleCat.hom_ext (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero)).Splitting :=
    .ofExactOfRetraction _ ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (LinearMap.exact_subtype_mkQ N)) (ModuleCat.ofHom r) (ModuleCat.hom_ext hr)
      ((ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective)
  let σ : (ShortComplex.mk (J.formDualComplexMap (S.map π))
      (J.formDualComplexMap (S.map (ModuleCat.ofHom N.subtype))) _).Splitting :=
    (σ₀.map S).op.map J.formDualComplexFunctor
  -- By definition a functor maps the section of a splitting to that of the image, and the section
  -- of the opposite of a splitting is its retraction, here `r`.
  have hσ : σ.s = J.formDualComplexMap (S.map (ModuleCat.ofHom r)) := rfl
  refine (isRelativePoincare_iff_of_splitting σ rfl η).2 ?_
  -- Pulling back along the duals of `r` and `π` commutes with the identification of the dual of a
  -- module in degree `0` with its coefficient dual in degree `0`.
  have hcomp : J.pairingComplexMap (J.formDualComplexSingleIso P).hom
        (J.formDualComplexSingleIso P).hom ≫
      J.pairingComplexMap (J.formDualComplexMap (S.map (ModuleCat.ofHom r)))
        (J.formDualComplexMap (S.map π)) =
      J.pairingComplexMap (S.map (ModuleCat.ofHom (J.formDualMap r)))
        (S.map (ModuleCat.ofHom (J.formDualMap N.mkQ))) ≫
          J.pairingComplexMap (J.formDualComplexSingleIso _).hom
            (J.formDualComplexSingleIso Q).hom := by
    rw [← pairingComplexMap_comp, ← pairingComplexMap_comp]
    exact congrArg₂ _ (J.formDualComplexMap_single_map_comp_formDualComplexSingleIso_hom _)
      (J.formDualComplexMap_single_map_comp_formDualComplexSingleIso_hom _)
  rw [hη, hσ, ofForm_form, symmetricPairingHomologyForget_homologyMap, ← AddCommGrpCat.comp_apply,
    ← homologyMap_comp, hcomp, homologyMap_comp, AddCommGrpCat.comp_apply]
  exact (isNonsingularPairing_homologyMap_iff (.ofIso (J.formDualComplexSingleIso _))
    (.ofIso (J.formDualComplexSingleIso _)) _).2
      ((isNonsingularPairing_homologyMap_singleFormClass_iff _ _ _ _).2
        (hN.inverseForm_comp_bijective hb hr))

end Lagrangian

/-! ### The Lagrangian of a Poincaré pair -/

section Boundary

variable {K K' : ChainComplex (ModuleCat.{v} R) ℤ}

/-- The equation `g^* φ + d ψ = 0` for a relative symmetric cycle `(φ, ψ)` on `g : K' ⟶ K`, where
`K` is concentrated in degree `0` and `K'` in degrees `0` and `-1`. In terms of the coefficients
`φ₀`, `ψ₀` and `ψ₁`, its components say that `ψ₁` is symmetric, express `ψ₀` in degrees `(0, -1)`
by `ψ₀` in degrees `(-1, 0)` and `ψ₁`, and compute the pullback of `φ₀` to `K'_0`. -/
private lemma relativeCycle_equations {g : K' ⟶ K} (hK : ∀ i, i ≠ 0 → IsZero (K.X i))
    (hK' : ∀ i, i ≠ 0 → i ≠ -1 → IsZero (K'.X i)) {φ : (J.symmetricPairingComplex K).X 0}
    {ψ : (J.symmetricPairingComplex K').X 1}
    (h : ((J.symmetricPairingComplexMap g).f 0).hom φ +
      ((J.symmetricPairingComplex K').d 1 0).hom ψ = 0) :
    J.formTranspose ((J.symmetricPairingCoeff K' 1 1).hom ψ (-1) (-1) ⟨by simp⟩) =
        (J.symmetricPairingCoeff K' 1 1).hom ψ (-1) (-1) ⟨by simp⟩ ∧
      (∀ x q, (J.symmetricPairingCoeff K' 1 0).hom ψ 0 (-1) ⟨by simp⟩ x q =
        J ((J.symmetricPairingCoeff K' 1 0).hom ψ (-1) 0 ⟨by simp⟩ q x) -
          (J.symmetricPairingCoeff K' 1 1).hom ψ (-1) (-1) ⟨by simp⟩ ((K'.d 0 (-1)).hom x) q) ∧
      ∀ x y, (J.symmetricPairingCoeff K 0 0).hom φ 0 0 ⟨by simp⟩ ((g.f 0).hom x) ((g.f 0).hom y) +
        (J.symmetricPairingCoeff K' 1 0).hom ψ 0 (-1) ⟨by simp⟩ x ((K'.d 0 (-1)).hom y) +
          (J.symmetricPairingCoeff K' 1 0).hom ψ (-1) 0 ⟨by simp⟩ ((K'.d 0 (-1)).hom x) y = 0 := by
  have hg (q : K'.X (-1)) : (g.f (-1)).hom q = 0 :=
    have := ModuleCat.subsingleton_of_isZero (hK (-1) (by simp))
    Subsingleton.elim _ _
  have hd (q : K'.X (-1)) : (K'.d (-1) (-2)).hom q = 0 :=
    have := ModuleCat.subsingleton_of_isZero (hK' (-2) (by simp) (by simp))
    Subsingleton.elim _ _
  have hc (r : ℕ) {p q : ℤ} (hpq : p + q + (0 + r) = 0) (x : K'.X p) (y : K'.X q) :
      (J.symmetricPairingCoeff K 0 r).hom φ p q ⟨hpq⟩ ((g.f p).hom x) ((g.f q).hom y) +
        (J.symmetricPairingCoeff K' 0 r).hom (((J.symmetricPairingComplex K').d 1 0).hom ψ)
          p q ⟨hpq⟩ x y = 0 := by
    have := congr((J.symmetricPairingCoeff K' 0 r).hom $h p q ⟨hpq⟩ x y)
    rw [map_add, map_zero, pairingComplex_X_add_apply, LinearMap.add_apply, add_apply,
      symmetricPairingComplexMap_f_coeff_apply] at this
    simpa using this
  refine ⟨?_, fun x q ↦ ?_, fun x y ↦ ?_⟩
  · ext x y
    have h₂ := hc 2 (p := -1) (q := -1) (by simp) x y
    rw [hg, symmetricPairingComplex_d_coeff_succ_apply (by simp) 1 ψ (p' := -2) (q' := -2)
      (by simp) (by simp) (by simp), hd, hd] at h₂
    have h₂' : (J.symmetricPairingCoeff K' 1 1).hom ψ (-1) (-1) ⟨by simp⟩ x y -
        J ((J.symmetricPairingCoeff K' 1 1).hom ψ (-1) (-1) ⟨by simp⟩ y x) = 0 := by
      simpa [Int.negOnePow_even 2 even_two, sub_eq_add_neg] using h₂
    rw [formTranspose_apply, sub_eq_zero.1 h₂']
  · have h₁ := hc 1 (p := 0) (q := -1) (by simp) x q
    rw [hg, symmetricPairingComplex_d_coeff_succ_apply (by simp) 0 ψ (p' := -1) (q' := -2)
      (by simp) (by simp) (by simp), hd] at h₁
    have h₁' : J ((J.symmetricPairingCoeff K' 1 0).hom ψ (-1) 0 ⟨by simp⟩ q x) -
        (J.symmetricPairingCoeff K' 1 1).hom ψ (-1) (-1) ⟨by simp⟩ ((K'.d 0 (-1)).hom x) q -
          (J.symmetricPairingCoeff K' 1 0).hom ψ 0 (-1) ⟨by simp⟩ x q = 0 := by
      rw [← h₁]
      simp
      abel
    exact (sub_eq_zero.1 h₁').symm
  · have h₀ := hc 0 (p := 0) (q := 0) (by simp) x y
    rw [symmetricPairingComplex_d_coeff_zero_apply ψ (p' := -1) (q' := -1) (by simp)
      (by simp) (by simp)] at h₀
    simpa [add_assoc] using h₀

/-- The duality class of a relative symmetric cycle `(φ, ψ)` on `g : K' ⟶ K`, with `K_1 = 0`, is
represented by a cycle `w` of pairings of the mapping cone of `g` with `K'` whose values on an
element `x = (x₁, x₂)` of the cone are `φ₀(x₂, g v) - ψ₀(x₁, v)` in degree `0`, and `-ψ₀(x₁, v)` in
degree `1`. -/
private lemma exists_dualityCycle {g : K' ⟶ K} (hK : IsZero (K.X 1))
    (z : (J.relativeSymmetricPairingComplex g).cycles 1)
    (hz : IsRelativePoincare g (m := 1) (n := 0) rfl
      (((J.relativeSymmetricPairingComplex g).homologyπ 1).hom z))
    {φ : (J.symmetricPairingComplex K).X 0} {ψ : (J.symmetricPairingComplex K').X 1}
    (hφ : (homotopyCofiber.fstX (J.symmetricPairingComplexMap g) 1 0 rfl).hom
      (((J.relativeSymmetricPairingComplex g).iCycles 1).hom z) = φ)
    (hψ : (homotopyCofiber.sndX (J.symmetricPairingComplexMap g) 1).hom
      (((J.relativeSymmetricPairingComplex g).iCycles 1).hom z) = ψ) :
    ∃ w : (J.pairingComplex (homotopyCofiber g) K').cycles 0,
      IsNonsingularPairing (((J.pairingComplex (homotopyCofiber g) K').homologyπ 0).hom w) ∧
      (∀ (x : (homotopyCofiber g).X 0) (v : K'.X 0),
        ((J.pairingComplex (homotopyCofiber g) K').iCycles 0).hom w 0 0 ⟨rfl⟩ x v =
          (J.symmetricPairingCoeff K 0 0).hom φ 0 0 ⟨by simp⟩
              ((homotopyCofiber.sndX g 0).hom x) ((g.f 0).hom v) -
            (J.symmetricPairingCoeff K' 1 0).hom ψ (-1) 0 ⟨by simp⟩
              ((homotopyCofiber.fstX g 0 (-1) (by simp)).hom x) v) ∧
      ∀ (x : (homotopyCofiber g).X 1) (v : K'.X (-1)),
        ((J.pairingComplex (homotopyCofiber g) K').iCycles 0).hom w 1 (-1) ⟨rfl⟩ x v =
          -(J.symmetricPairingCoeff K' 1 0).hom ψ 0 (-1) ⟨by simp⟩
              ((homotopyCofiber.fstX g 1 0 rfl).hom x) v := by
  obtain ⟨w, hw, hwv⟩ := J.exists_relativeDualityClass_homologyπ_eq g (m := 1) (n := 0) rfl z
  rw [isRelativePoincare_iff, hw] at hz
  simp only [ChainComplex.homotopyFixedPointsπ_f, AddCommGrpCat.comp_apply,
    pairingComplex_XIsoOfEq_hom_apply] at hwv
  subst hφ hψ
  refine ⟨w, hz, fun x v ↦ ?_, fun x v ↦ ?_⟩
  · rw [hwv 0 0 (-1) rfl (by simp), Int.negOnePow_zero, one_smul]
  · have := ModuleCat.subsingleton_of_isZero hK
    rw [hwv 1 (-1) 0 rfl rfl, Int.negOnePow_zero, one_smul,
      Subsingleton.elim ((homotopyCofiber.sndX g 1).hom x) 0, map_zero, zero_apply, zero_sub]

/-- **A relative Poincaré structure in dimension one, on elements.** Let `g : K' ⟶ K` be a map from
a complex in degrees `0` and `-1` to one in degree `0`, and let `z = (φ, ψ)` be a relative symmetric
cycle whose class satisfies the relative Poincaré condition, and let `β = φ₀`. There are pairings
`s`, which is `ψ₀` in degrees `(-1, 0)`, and `ω` with the following five properties. The first is
`ω = ψ₁`, which relates `ω` to the relative Wu class. The second is the symmetry of `ω`, which makes
the metabolic form of `-ω` symmetric. The last three are the equation satisfied by the cycle, and
the injectivity and surjectivity of the duality map on homology: these are the hypotheses `h₀`, `h₁`
and `h₂` of `exists_isLagrangian_prodForm`. -/
private lemma exists_lagrangianData {g : K' ⟶ K} (hK : ∀ i, i ≠ 0 → IsZero (K.X i))
    (hK' : ∀ i, i ≠ 0 → i ≠ -1 → IsZero (K'.X i))
    (z : (J.relativeSymmetricPairingComplex g).cycles 1)
    (hz : IsRelativePoincare g (m := 1) (n := 0) rfl
      (((J.relativeSymmetricPairingComplex g).homologyπ 1).hom z))
    {φ : (J.symmetricPairingComplex K).X 0} {ψ : (J.symmetricPairingComplex K').X 1}
    (hφ : (homotopyCofiber.fstX (J.symmetricPairingComplexMap g) 1 0 rfl).hom
      (((J.relativeSymmetricPairingComplex g).iCycles 1).hom z) = φ)
    (hψ : (homotopyCofiber.sndX (J.symmetricPairingComplexMap g) 1).hom
      (((J.relativeSymmetricPairingComplex g).iCycles 1).hom z) = ψ)
    {β : K.X 0 →ₗ[R] J.FormDual (K.X 0)}
    (hβ : (J.symmetricPairingCoeff K 0 0).hom φ 0 0 ⟨by simp⟩ = β) :
    ∃ (s : K'.X (-1) →ₗ[R] J.FormDual (K'.X 0)) (ω : K'.X (-1) →ₗ[R] J.FormDual (K'.X (-1))),
      (J.symmetricPairingCoeff K' 1 1).hom ψ (-1) (-1) ⟨by simp⟩ = ω ∧ J.formTranspose ω = ω ∧
      (∀ x y, β ((g.f 0).hom x) ((g.f 0).hom y) + J (s ((K'.d 0 (-1)).hom y) x) -
        ω ((K'.d 0 (-1)).hom x) ((K'.d 0 (-1)).hom y) + s ((K'.d 0 (-1)).hom x) y = 0) ∧
      (∀ k q (f : J.FormDual (K'.X (-1))),
        (∀ v, β k ((g.f 0).hom v) + s q v = f ((K'.d 0 (-1)).hom v)) →
          ∃ x, (g.f 0).hom x = k ∧ (K'.d 0 (-1)).hom x = q ∧ ∀ v, f v = ω q v - J (s v x)) ∧
      ∀ h : J.FormDual (K'.X 0), ∃ k q, ∃ f : J.FormDual (K'.X (-1)),
        ∀ v, h v = β k ((g.f 0).hom v) + s q v + f ((K'.d 0 (-1)).hom v) := by
  have h10 : (down ℤ).Rel 1 0 := rfl
  have h01 : (down ℤ).Rel 0 (-1) := by simp
  have hd : ((J.symmetricPairingComplexMap g).f 0).hom φ +
      ((J.symmetricPairingComplex K').d 1 0).hom ψ = 0 := by
    rw [← hφ, ← hψ, ← homotopyCofiber.addCommGrpCat_d_sndX_apply _ h10,
      addCommGrpCat_d_iCycles_apply, map_zero]
  obtain ⟨hω, ht, h₀⟩ := relativeCycle_equations hK hK' hd
  have hK₂ : Subsingleton (K'.X (-2)) :=
    ModuleCat.subsingleton_of_isZero (hK' (-2) (by simp) (by simp))
  obtain ⟨w, hw, hval₀, hval₁⟩ := exists_dualityCycle (hK 1 (by simp)) z hz hφ hψ
  refine ⟨(J.symmetricPairingCoeff K' 1 0).hom ψ (-1) 0 ⟨by simp⟩,
    (J.symmetricPairingCoeff K' 1 1).hom ψ (-1) (-1) ⟨by simp⟩, rfl, hω,
    fun x y ↦ ?_, fun k q f hf ↦ ?_, fun h ↦ ?_⟩
  · rw [← hβ, ← h₀ x y, ht]
    abel
  · -- The relative cycle `((-q, k), f)` of the duality map is a relative boundary.
    let x : (homotopyCofiber g).X 0 := (homotopyCofiber.inrX g 0).hom k -
      (homotopyCofiber.inlX g (-1) 0 h01).hom q
    have hx : ((homotopyCofiber g).d 0 (0 - 1)).hom x = 0 :=
      have : Subsingleton ((homotopyCofiber g).X (0 - 1)) := ModuleCat.subsingleton_of_isZero
        (homotopyCofiber.isZero_X g (0 - 1) (hK _ (by simp)) fun j hj ↦
          hK' j (by simp at hj; omega) (by simp at hj; omega))
      Subsingleton.elim _ _
    obtain ⟨u, hu, f', hf'⟩ := hw.exists_d_eq (p' := 1) (q := 0) (q' := -1) (q'' := -2) rfl rfl
      rfl rfl hx (y := f) fun v ↦ by
        rw [hval₀, ← hf, ← hβ]
        simp [x]
    have hu₁ := homotopyCofiber.d_fstX_apply g h10 h01 u
    have hu₂ := homotopyCofiber.d_sndX_apply g h10 u
    rw [hu] at hu₁ hu₂
    have hq : (K'.d 0 (-1)).hom ((homotopyCofiber.fstX g 1 0 h10).hom u) = q := by
      simpa [x] using hu₁.symm
    refine ⟨(homotopyCofiber.fstX g 1 0 h10).hom u, ?_, hq, fun v ↦ ?_⟩
    · have := ModuleCat.subsingleton_of_isZero (hK 1 (by simp))
      rw [Subsingleton.elim ((homotopyCofiber.sndX g 1).hom u) 0, map_zero, add_zero] at hu₂
      simpa [x] using hu₂.symm
    · rw [hf', hval₁, ht, hq, Subsingleton.elim ((K'.d (-1) (-2)).hom v) 0, map_zero, add_zero,
        Int.negOnePow_zero, one_smul, neg_sub]
  · have hK₃ : Subsingleton (K'.X 1) :=
      ModuleCat.subsingleton_of_isZero (hK' 1 (by simp) (by simp))
    obtain ⟨u, -, f, hf⟩ := hw.exists_d_eq (p := -1) (p' := 0) (q := 1) (q' := 0) (q'' := -1) rfl
      rfl rfl rfl (x := 0) (y := h) (map_zero _) fun v ↦ by
        rw [Subsingleton.elim v 0]; simp
    refine ⟨-(homotopyCofiber.sndX g 0).hom u, (homotopyCofiber.fstX g 0 (-1) h01).hom u, f,
      fun v ↦ ?_⟩
    rw [hf, hval₀, ← hβ]
    simp [neg_add_eq_sub]

end Boundary

/-- **The Lagrangian of a pair.** Let `β` be a nonsingular pairing on `P`, let `Q` be a reflexive
module, let `L` be a module such that `DL` is projective, and let `g : L → P`, `d : L → Q`,
`s : Q → DL` and `ω : Q → DQ` be linear maps. If the range of `x ↦ (g x, (d x, J (s(·)(x))))` is
isotropic for the sum of `β` and the metabolic form of `-ω` (`h₀`) and contains its orthogonal
(`h₁`), and every functional on `L` is given by pairing with an element of `P × (Q × DQ)` (`h₂`),
then this sum has a Lagrangian. -/
private lemma exists_isLagrangian_prodForm {P Q L : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L] [Module.Projective R (J.FormDual L)]
    (hQ : Function.Bijective (J.formDualEval Q)) (β : P ≃ₗ[R] J.FormDual P) (g : L →ₗ[R] P)
    (d : L →ₗ[R] Q) (s : Q →ₗ[R] J.FormDual L) (ω : Q →ₗ[R] J.FormDual Q)
    (h₀ : ∀ x y, β (g x) (g y) + J (s (d y) x) - ω (d x) (d y) + s (d x) y = 0)
    (h₁ : ∀ k q (f : J.FormDual Q), (∀ v, β k (g v) + s q v = f (d v)) →
      ∃ x, g x = k ∧ d x = q ∧ ∀ v, f v = ω q v - J (s v x))
    (h₂ : ∀ h : J.FormDual L, ∃ k q, ∃ f : J.FormDual Q, ∀ v, h v = β k (g v) + s q v + f (d v)) :
    ∃ N, IsLagrangian (J.prodForm β (metabolicForm hQ (-ω))).toLinearMap N := by
  let j : L →ₗ[R] P × (Q × J.FormDual Q) := g.prod (d.prod (J.formTranspose s))
  have hj (x : P × (Q × J.FormDual Q)) (y : L) :
      (J.formDualMap j ∘ₗ (J.prodForm β (metabolicForm hQ (-ω))).toLinearMap) x y =
        β x.1 (g y) + s x.2.1 y + (x.2.2 (d y) - ω x.2.1 (d y)) := by
    simp [j]
    abel
  -- The Lagrangian is the range of `j`.
  refine ⟨_, isLagrangian_range j (fun x ↦ ⟨fun hx ↦ ?_, ?_⟩) fun h ↦ ?_⟩
  · obtain ⟨y, hy₁, hy₂, hy₃⟩ := h₁ x.1 x.2.1 (ω x.2.1 - x.2.2) fun v ↦ by
      have := hj x v
      rw [hx, zero_apply] at this
      rw [sub_apply]
      linear_combination (norm := module) -this
    refine ⟨y, Prod.ext hy₁ (Prod.ext hy₂ (FormDual.ext fun v ↦ ?_))⟩
    simpa [j] using (hy₃ v).symm
  · rintro ⟨y, rfl⟩
    refine FormDual.ext fun v ↦ ?_
    rw [hj, zero_apply, ← h₀ y v]
    simp [j]
    abel
  · obtain ⟨k, q, f, hf⟩ := h₂ h
    refine ⟨(k, (q, f + ω q)), FormDual.ext fun v ↦ ?_⟩
    rw [hj, hf]
    simp

end SymmetricPoincareComplex

open SymmetricPoincareComplex

/-! ### Forms and their Poincaré complexes -/

namespace NonsingularSymmetricForm

/-- The **zero-dimensional symmetric Poincaré complex** of a nonsingular symmetric form, with the
underlying module in degree `0`. -/
def toPoincareComplex (X : J.NonsingularSymmetricForm) : J.SymmetricPoincareComplex 0 :=
  ofForm X.carrier X.form X.formTranspose_form

variable (X Y : J.NonsingularSymmetricForm)

/-- The Poincaré complex of a form in terms of
`TauCeti.ModuleWithInvolution.SymmetricPoincareComplex.ofForm`. -/
theorem toPoincareComplex_def :
    X.toPoincareComplex = ofForm X.carrier X.form X.formTranspose_form :=
  (rfl)

/-- The Poincaré complex of the negative of a form is the negative of its Poincaré complex. -/
@[simp]
theorem toPoincareComplex_neg : (-X).toPoincareComplex = -X.toPoincareComplex := by
  rw [toPoincareComplex_def, toPoincareComplex_def]
  exact ofForm_trans_neg _ (-X).formTranspose_form

variable (J) in
/-- The Poincaré complex of the zero form is isometric to the zero Poincaré complex. -/
@[simp]
theorem isIsometric_toPoincareComplex_zero :
    SymmetricPoincareComplex.IsIsometric (0 : J.NonsingularSymmetricForm).toPoincareComplex 0 := by
  have h : J.inverseForm (0 : J.NonsingularSymmetricForm).form = 0 := by
    ext f g
    rw [inverseForm_apply, Subsingleton.elim (LinearEquiv.symm _ f) 0]
    simp
  rw [toPoincareComplex_def]
  refine SymmetricPoincareComplex.isIsometric_iff.2
    ⟨((single (ModuleCat.{v} R) (down ℤ) 0).map_isZero
      (ModuleCat.isZero_of_subsingleton _)).iso HomologicalComplex.isZero_zero, ?_⟩
  simp only [ofForm_form, h, singleFormClass_zero, map_zero, zero_form]

/-- The Poincaré complexes of two forms are isometric if and only if the forms are. -/
@[simp]
theorem isIsometric_toPoincareComplex_iff :
    SymmetricPoincareComplex.IsIsometric X.toPoincareComplex Y.toPoincareComplex ↔
      IsIsometric X Y := by
  rw [toPoincareComplex_def, toPoincareComplex_def]
  exact SymmetricPoincareComplex.isIsometric_iff.trans
    ((exists_iso_ofForm_ofForm_iff _ _).trans isIsometric_iff.symm)

/-- The Poincaré complex of an orthogonal sum is isometric to the orthogonal sum of the Poincaré
complexes. -/
theorem isIsometric_toPoincareComplex_orthogonalSum :
    SymmetricPoincareComplex.IsIsometric
      (X.toPoincareComplex.orthogonalSum Y.toPoincareComplex)
      (X.orthogonalSum Y).toPoincareComplex := by
  rw [toPoincareComplex_def, toPoincareComplex_def, toPoincareComplex_def]
  exact SymmetricPoincareComplex.isIsometric_iff.2 (exists_iso_orthogonalSum_ofForm _ _)

/-- If the second action of `J` identifies `R` with `End_R(M)`, then every zero-dimensional Poincaré
complex is isometric to that of a form. -/
theorem exists_isIsometric_toPoincareComplex (h : Function.Bijective J.secondAction)
    (C : J.SymmetricPoincareComplex 0) :
    ∃ X : J.NonsingularSymmetricForm,
      SymmetricPoincareComplex.IsIsometric X.toPoincareComplex C := by
  obtain ⟨b, hb, he⟩ := C.exists_iso_ofForm h
  refine ⟨⟨C.complex.X 0, inferInstance, inferInstance, b, hb⟩, ?_⟩
  rw [toPoincareComplex_def]
  exact (SymmetricPoincareComplex.isIsometric_iff.2 he).symm

variable {X Y}

/-- The Poincaré complex of a metabolic form is the boundary of a Poincaré pair whose target is
concentrated in degree `0`. -/
theorem IsMetabolic.exists_boundary_eq (h : IsMetabolic X) :
    ∃ P : J.SymmetricPoincarePair 0,
      P.boundary = X.toPoincareComplex ∧ ∀ i, i ≠ 0 → IsZero (P.complex.X i) := by
  obtain ⟨N, hN⟩ := isMetabolic_iff.1 h
  rw [toPoincareComplex_def]
  exact exists_boundary_eq_ofForm _ hN

/-- If a Poincaré complex `C` is isometric to that of a form `b` on `P`, then there is an
isomorphism of `P` with `(DC)_0` which is an isometry from `b` to every form on `(DC)_0`
representing the symmetric structure of `C`. -/
private lemma exists_symmetricFormClass_eq_of_isIsometric {C : J.SymmetricPoincareComplex 0}
    (h : SymmetricPoincareComplex.IsIsometric X.toPoincareComplex C) :
    ∃ g : X.carrier ≃ₗ[R] (J.formDualComplex C.complex).X 0,
      ∀ {β : (J.formDualComplex C.complex).X 0 →ₗ[R]
          J.FormDual ((J.formDualComplex C.complex).X 0)} (hβ : J.formTranspose β = β)
        (hd : ∀ x y, β (((J.formDualComplex C.complex).d 1 0).hom x) y = 0),
        symmetricFormClass β hβ hd = C.form →
          ∀ x y, β (g x) (g y) = X.form x y := by
  rw [toPoincareComplex_def] at h
  obtain ⟨e, he⟩ := SymmetricPoincareComplex.isIsometric_iff.1 h
  let E : J.formDualComplex C.complex ≅
      (single (ModuleCat.{v} R) (down ℤ) 0).obj (.of R (J.FormDual X.carrier)) :=
    J.formDualComplexFunctor.mapIso e.op ≪≫ J.formDualComplexSingleIso X.carrier
  let θ := (Hom.isoApp E 0 ≪≫
    singleObjXSelf (down ℤ) 0 (ModuleCat.of R (J.FormDual X.carrier))).toLinearEquiv
  -- By definition, the linear map underlying a composite of isomorphisms is the composite.
  have hθ (x) : θ x = (singleObjXSelf (down ℤ) 0 (ModuleCat.of R (J.FormDual X.carrier))).hom.hom
      ((E.hom.f 0).hom x) := rfl
  have hEhom : E.hom = J.formDualComplexMap e.hom ≫ (J.formDualComplexSingleIso X.carrier).hom := by
    simp [E]
  refine ⟨X.form.trans θ.symm, fun {β} hβ hd h ↦ ?_⟩
  suffices hθβ : ∀ x y, J.inverseForm X.form (θ x) (θ y) = β x y from fun x y ↦ by
    simp [← hθβ, inverseForm_apply_apply X.formTranspose_form]
  intro x y
  have hE : (homologyMap (J.symmetricPairingComplexMap E.hom) 0).hom (singleFormClass
      (P := .of R (J.FormDual X.carrier)) (J.inverseForm X.form)
        (formTranspose_inverseForm X.formTranspose_form)) = C.form := by
    rw [← he, ofForm_form, hEhom]
    -- The degree in `he` is a cast of `0 : ℕ`, which is `0` by definition.
    exact (J.homologyMap_symmetricPairingComplexMap_comp_apply (n := 0) _ _ _).symm
  rw [singleFormClass_def _ _ (by
      rw [formTranspose_formDualMap_comp_comp, formTranspose_inverseForm X.formTranspose_form])
      (by simp),
    homologyMap_symmetricPairingComplexMap_symmetricFormClass, ← h,
    symmetricFormClass_inj _ _ _ fun i hi ↦
      isZero_formDualComplex_X _ (C.isZero_X _ (by omega))] at hE
  rw [hθ, hθ]
  simpa only [LinearMap.comp_apply, formDualMap_apply] using congr($hE x y)

/-- If a Poincaré pair of dimension one is even and `z = (φ, ψ)` is a cycle representing its
relative structure, then the diagonal values of the coefficient `ω = ψ₁`, a symmetric pairing on
`D(C'_1)`, are norms: they are values of the relative Wu class. -/
private lemma exists_add_apply_eq_of_isEven {P : J.SymmetricPoincarePair 0} (hP : P.IsEven)
    (z : (J.relativeSymmetricPairingComplex (J.formDualComplexMap P.hom)).cycles 1)
    (hz : ((J.relativeSymmetricPairingComplex (J.formDualComplexMap P.hom)).homologyπ 1).hom z =
      P.form)
    {ω : (J.formDualComplex P.complex).X (-1) →ₗ[R]
      J.FormDual ((J.formDualComplex P.complex).X (-1))}
    (hω : J.formTranspose ω = ω)
    (hωz : (J.symmetricPairingCoeff (J.formDualComplex P.complex) 1 1).hom
      ((homotopyCofiber.sndX (J.symmetricPairingComplexMap (J.formDualComplexMap P.hom)) 1).hom
        (((J.relativeSymmetricPairingComplex (J.formDualComplexMap P.hom)).iCycles 1).hom z))
          (-1) (-1) ⟨by simp⟩ = ω) (x : (J.formDualComplex P.complex).X (-1)) :
    ∃ a, a + J a = ω x x := by
  have h₁ : Subsingleton ((J.formDualComplex P.complex).X (-1 - 1)) :=
    ModuleCat.subsingleton_of_isZero (isZero_formDualComplex_X _ (P.isZero_X _ (by omega)))
  have h₂ : Subsingleton ((J.formDualComplex P.boundary.complex).X (-1)) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_formDualComplex_X _ (P.boundary.isZero_X _ (by omega)))
  have hx := apply_eq_apply_swap_of_formTranspose_eq hω x x
  subst hωz
  obtain ⟨y, hy⟩ := J.exists_relativeWuClass_homologyπ_eq P.hom 1 (m := 1) (p := -1) rfl rfl x
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  -- The degrees in the definition of even pairs involve the cast of `0 : ℕ`, which is `0` by
  -- definition.
  have h₀ : J.relativeWuClass P.hom 1 (m := 1) (p := -1) rfl rfl P.form = 0 :=
    SymmetricPoincarePair.isEven_iff.1 hP
  rw [← TateZero.mk_eq_zero_iff hx, ← hy z hx, hz, h₀, LinearMap.zero_apply]

/-- **A form whose Poincaré complex is a boundary is stably metabolic.** For an invertible
coefficient, if the Poincaré complex of `X` is isometric to the boundary of a Poincaré pair, then
the orthogonal sum of `X` with some metabolic form is metabolic. If the pair is even, then this
metabolic form can be chosen to be even. -/
theorem exists_isMetabolic_orthogonalSum (hJ : J.IsInvertible) (P : J.SymmetricPoincarePair 0)
    (h : SymmetricPoincareComplex.IsIsometric X.toPoincareComplex P.boundary) :
    ∃ A : J.NonsingularSymmetricForm,
      IsMetabolic A ∧ IsMetabolic (X.orthogonalSum A) ∧ (P.IsEven → A.IsEven) := by
  have := hJ.finite
  have := hJ.projective
  have hK (i : ℤ) (hi : i ≠ 0) : IsZero ((J.formDualComplex P.boundary.complex).X i) :=
    isZero_formDualComplex_X _ (P.boundary.isZero_X _ (by omega))
  have hK' (i : ℤ) (hi : i ≠ 0) (hi' : i ≠ -1) : IsZero ((J.formDualComplex P.complex).X i) :=
    isZero_formDualComplex_X _ (P.isZero_X _ (by omega))
  obtain ⟨z, hz⟩ := addCommGrpCat_homologyπ_surjective _ _ P.form
  obtain ⟨g, hg⟩ := exists_symmetricFormClass_eq_of_isIsometric h
  obtain ⟨β, hβ, hd, hβz, hβδ⟩ := exists_symmetricFormClass_eq_homologyδ (fun i hi ↦ hK i hi.ne) z
  replace hβδ : symmetricFormClass β hβ hd = P.boundary.form := by
    rw [hβδ, ← P.homologyδ_form, ← hz]
    rfl -- the dimension of `P.boundary`, a cast of `0 : ℕ`, is `0` by definition
  have hβb : Function.Bijective β := by
    rw [← isPoincare_symmetricFormClass_iff hK β hβ hd, hβδ]
    exact P.boundary.isPoincare
  have hP : IsRelativePoincare (J.formDualComplexMap P.hom) (m := 1) (n := 0) rfl
      (((J.relativeSymmetricPairingComplex _).homologyπ 1).hom z) := by
    have h := P.isRelativePoincare
    rw [← hz] at h
    exact h -- the casts of `0 : ℕ` in the degrees of `h` are `0` by definition
  obtain ⟨s, ω, hωψ, hω, h₀, h₁, h₂⟩ := exists_lagrangianData hK hK' z hP rfl rfl hβz
  have hQ := J.formDualEval_bijective (P := (J.formDualComplex P.complex).X (-1))
    hJ.bijective_secondAction
  have hω' : J.formTranspose (-ω) = -ω := by rw [map_neg, hω]
  let A : J.NonsingularSymmetricForm :=
    { carrier := .of R ((J.formDualComplex P.complex).X (-1) ×
        J.FormDual ((J.formDualComplex P.complex).X (-1)))
      finite := inferInstance
      projective := inferInstance
      form := metabolicForm hQ (-ω)
      formTranspose_form := formTranspose_metabolicForm hQ (-ω) hω' }
  let Z : J.NonsingularSymmetricForm :=
    { carrier := (J.formDualComplex P.boundary.complex).X 0
      finite := inferInstance
      projective := inferInstance
      form := .ofBijective β hβb
      formTranspose_form := hβ }
  -- `LinearEquiv.ofBijective β hβb` and `β` have the same values by definition.
  have hXZ : IsIsometric X Z := isIsometric_iff.2 ⟨g, hg hβ hd hβδ⟩
  have hZA : IsMetabolic (Z.orthogonalSum A) := isMetabolic_iff.2 <|
    exists_isLagrangian_prodForm hQ (.ofBijective β hβb) _ _ s ω h₀ h₁ h₂
  refine ⟨A, isMetabolic_iff.2 ⟨_, isLagrangian_metabolicForm hQ (-ω)⟩,
    hZA.of_isIsometric (hXZ.symm.orthogonalSum (.refl A)), fun hPe ↦ isEven_iff.2 fun x ↦
      (exists_add_apply_eq_metabolicForm_apply_self_iff hQ (-ω) x).2 ?_⟩
  obtain ⟨a, ha⟩ := exists_add_apply_eq_of_isEven hPe z hz hω hωψ x.1
  exact ⟨-a, by rw [map_neg, ← neg_add, ha, LinearMap.neg_apply, _root_.neg_apply]⟩

end NonsingularSymmetricForm

/-! ### The comparison homomorphism -/

namespace SymmetricWittGroup

open NonsingularSymmetricForm

variable (J) in
/-- **The comparison homomorphism** `W(R; M) → L^short_0(R; M)`, which sends the class of a form to
the class of its zero-dimensional Poincaré complex. -/
def toShortSymmetricLGroup : J.SymmetricWittGroup →+ J.ShortSymmetricLGroup 0 :=
  lift (fun X ↦ .mk X.toPoincareComplex)
    (fun X Y ↦ by
      rw [← ShortSymmetricLGroup.mk_orthogonalSum]
      exact (ShortSymmetricLGroup.mk_eq_mk_of_isIsometric
        (isIsometric_toPoincareComplex_orthogonalSum X Y)).symm)
    fun X hX ↦ by
      obtain ⟨P, hP, -⟩ := hX.exists_boundary_eq
      rw [← hP, ShortSymmetricLGroup.mk_boundary]

/-- The comparison homomorphism sends the class of a form to the class of its Poincaré complex. -/
@[simp]
theorem toShortSymmetricLGroup_mk (X : J.NonsingularSymmetricForm) :
    toShortSymmetricLGroup J (mk X) = .mk X.toPoincareComplex :=
  lift_mk _ _ _ X

/-- The comparison homomorphism is surjective if the second action of `J` identifies `R` with
`End_R(M)`: then every zero-dimensional Poincaré complex is that of a form. -/
theorem toShortSymmetricLGroup_surjective (h : Function.Bijective J.secondAction) :
    Function.Surjective (toShortSymmetricLGroup J) :=
  ShortSymmetricLGroup.mk_surjective.forall.2 fun C ↦ by
    obtain ⟨X, hX⟩ := exists_isIsometric_toPoincareComplex h C
    exact ⟨mk X, (toShortSymmetricLGroup_mk X).trans
      (ShortSymmetricLGroup.mk_eq_mk_of_isIsometric hX)⟩

/-- The comparison homomorphism is injective for an invertible coefficient. -/
theorem toShortSymmetricLGroup_injective (hJ : J.IsInvertible) :
    Function.Injective (toShortSymmetricLGroup J) := by
  -- A form whose Poincaré complex is isometric to a boundary has zero Witt class.
  have key {X : J.NonsingularSymmetricForm} {P : J.SymmetricPoincarePair 0}
      (h : SymmetricPoincareComplex.IsIsometric X.toPoincareComplex P.boundary) : mk X = 0 :=
    have ⟨A, hA, hXA, _⟩ := exists_isMetabolic_orthogonalSum hJ P h
    mk_eq_zero_iff.2 ⟨A, hA, hXA⟩
  refine (injective_iff_map_eq_zero _).2 (mk_surjective.forall.2 fun X hX ↦ ?_)
  rw [toShortSymmetricLGroup_mk, ShortSymmetricLGroup.mk_eq_zero_iff] at hX
  obtain ⟨P, Q, hPQ⟩ := hX
  obtain ⟨Y, hY⟩ := exists_isIsometric_toPoincareComplex hJ.bijective_secondAction P.boundary
  have hXY := key <| (isIsometric_toPoincareComplex_orthogonalSum X Y).symm.trans <|
    (SymmetricPoincareComplex.IsIsometric.orthogonalSum (.refl _) hY).trans hPQ
  rwa [mk_orthogonalSum, key hY, add_zero] at hXY

/-- **The symmetric Witt group is the zeroth short symmetric L-group**, for an invertible
coefficient: `W(R; M) ≃ L^short_0(R; M)`. -/
def equivShortSymmetricLGroup (hJ : J.IsInvertible) :
    J.SymmetricWittGroup ≃+ J.ShortSymmetricLGroup 0 :=
  .ofBijective (toShortSymmetricLGroup J)
    ⟨toShortSymmetricLGroup_injective hJ,
      toShortSymmetricLGroup_surjective hJ.bijective_secondAction⟩

/-- The isomorphism `equivShortSymmetricLGroup` is the comparison homomorphism. -/
@[simp]
theorem coe_equivShortSymmetricLGroup (hJ : J.IsInvertible) :
    (equivShortSymmetricLGroup hJ : J.SymmetricWittGroup →+ J.ShortSymmetricLGroup 0) =
      toShortSymmetricLGroup J :=
  (rfl)

/-- The isomorphism sends the class of a form to the class of its Poincaré complex. -/
@[simp]
theorem equivShortSymmetricLGroup_mk (hJ : J.IsInvertible) (X : J.NonsingularSymmetricForm) :
    equivShortSymmetricLGroup hJ (mk X) = .mk X.toPoincareComplex :=
  toShortSymmetricLGroup_mk X

/-- The inverse of the isomorphism sends the class of the Poincaré complex of a form to the class of
the form. -/
@[simp]
theorem equivShortSymmetricLGroup_symm_mk (hJ : J.IsInvertible) (X : J.NonsingularSymmetricForm) :
    (equivShortSymmetricLGroup hJ).symm (.mk X.toPoincareComplex) = mk X := by
  rw [AddEquiv.symm_apply_eq, equivShortSymmetricLGroup_mk]

end SymmetricWittGroup

end TauCeti.ModuleWithInvolution
