/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.AlgebraicCocycle
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Extension
import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# The Kottwitz set of an affine group over an archimedean local field

Let `F` be `ℝ` or `ℂ`. The Weil group of `F` is an extension of `Gal(ℂ/F)` by `ℂˣ`. For an affine
group `G` over `F`, **Kottwitz's set** `B(F, G)` is the set of classes of algebraic 1-cocycles of
this extension in `G(ℂ)`. It is the archimedean counterpart of the set of Frobenius-twisted
conjugacy classes `TauCeti.MaxUnramifiedCompletion.KottwitzSet`.

Over `ℂ` the Newton map identifies `B(ℂ, G)` with the conjugacy classes of cocharacters of `G`. Over
`ℝ`, an algebraic 1-cocycle `(ν, x)` satisfies `x(j) · conj(x(j)) = ν(-1)`. For `G = 𝔾ₘ` the left
side is positive, so only the cocharacters `z ↦ z ^ m` with `m` even occur.

## Main definitions

* `TauCeti.ClassFieldTheory.WeilGroupReal.KottwitzSet` and
  `TauCeti.ClassFieldTheory.WeilGroupComplex.KottwitzSet`: the sets `B(ℝ, G)` and `B(ℂ, G)`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.algebraicCocycleEquiv`: an algebraic 1-cocycle `(ν, x)` of
  `W_ℝ` is the same as the pair `(ν, x(j))`.

## Main results

* `TauCeti.ClassFieldTheory.WeilGroupReal.baseChangeEquiv_cocycle_j_mul_smul`: the relation
  `x(j) · conj(x(j)) = ν(-1)`.
* `TauCeti.ClassFieldTheory.WeilGroupReal.mk_eq_mk_iff`: when two pairs `(ν, x(j))` have the same
  class in `B(ℝ, G)`.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.kottwitzSetEquiv`: the set `B(ℂ, G)` is the set of
  conjugacy classes of cocharacters of `G`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §2 and §10.2.
-/

public section

open CategoryTheory

namespace TauCeti.ClassFieldTheory

open TauCeti.CommHopfAlgCat GaloisPoints

namespace WeilGroupReal

/-- **Kottwitz's set `B(ℝ, G)`** of the affine group `G` over `ℝ` with coordinate Hopf algebra `H`:
the classes of algebraic 1-cocycles of the Weil group of `ℝ` in `G(ℂ)`. -/
abbrev KottwitzSet (H : _root_.CommHopfAlgCat.{0} ℝ) : Type :=
  AlgebraicH1 extension H

/-- The relation `x(z) = ν(z)` for `z ∈ ℂˣ`. -/
@[simp]
theorem baseChangeEquiv_cocycle_includeComplex {H : _root_.CommHopfAlgCat.{0} ℝ}
    (b : AlgebraicCocycle extension H) (z : ℂˣ) :
    baseChangeEquiv ℝ ℂ H (b.cocycle (includeComplex z)) =
      Cocharacter.pointsHom ℂ b.cocharacter.hom z := by
  rw [← extension_inl, b.baseChangeEquiv_cocycle_inl]

/-- The relation `Ad(x(w)) ∘ σ(ν) = ν` for `w ∈ W_ℝ` over `σ`. -/
@[simp]
theorem conjIso_cocycle_comp {H : _root_.CommHopfAlgCat.{0} ℝ}
    (b : AlgebraicCocycle extension H) (w : WeilGroupReal) :
    (conjIso (b.cocycle w)).hom ≫
        CocharacterClass.scalarConjCocharacter (toGalois w) b.cocharacter =
      b.cocharacter := by
  rw [← extension_rightHom, b.conjIso_cocycle_comp]

/-- The value `x(j)` of an algebraic 1-cocycle `(ν, x)` of `W_ℝ` satisfies
`x(j) · conj(x(j)) = ν(-1)`. -/
theorem baseChangeEquiv_cocycle_j_mul_smul {H : _root_.CommHopfAlgCat.{0} ℝ}
    (b : AlgebraicCocycle extension H) :
    baseChangeEquiv ℝ ℂ H (b.cocycle j * Complex.conjAe • b.cocycle j) =
      Cocharacter.pointsHom ℂ b.cocharacter.hom (-1) := by
  rw [← baseChangeEquiv_cocycle_includeComplex, ← j_mul_j, b.cocycle_mul, extension_rightHom,
    toGalois_j]

/-- An algebraic 1-cocycle `(ν, x)` of `W_ℝ` is determined by `ν` and `x(j)`. -/
theorem algebraicCocycle_ext {H : _root_.CommHopfAlgCat.{0} ℝ} {b c : AlgebraicCocycle extension H}
    (hν : b.cocharacter = c.cocharacter) (hj : b.cocycle j = c.cocycle j) : b = c := by
  have hz (z : ℂˣ) : b.cocycle (includeComplex z) = c.cocycle (includeComplex z) := by
    apply (baseChangeEquiv ℝ ℂ H).injective
    rw [baseChangeEquiv_cocycle_includeComplex, baseChangeEquiv_cocycle_includeComplex, hν]
  refine AlgebraicCocycle.ext hν (CrossedCocycle.ext fun w ↦ ?_)
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
  · exact hz z
  · rw [b.cocycle_mul, c.cocycle_mul, hj, hz]

section OfJ

variable {H : _root_.CommHopfAlgCat.{0} ℝ}
  {ν : baseChange (K := ℂ) H ⟶ _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)}
  {g : GaloisPoints ℝ H ℂ}

/-- The relation `g · conj(ν(z)) = ν(conj z) · g` for a point `g` with `Ad(g) ∘ conj(ν) = ν`. -/
private theorem mul_conjAe_smul_pointsHom
    (hν : (conjIso g).hom ≫ CocharacterClass.scalarConjCocharacter Complex.conjAe ν = ν) (z : ℂˣ) :
    g * Complex.conjAe • (baseChangeEquiv ℝ ℂ H).symm (Cocharacter.pointsHom ℂ ν.hom z) =
      (baseChangeEquiv ℝ ℂ H).symm (Cocharacter.pointsHom ℂ ν.hom (star z)) * g := by
  have hz : star z = Units.map (Complex.conjAe : ℂ →* ℂ) z := Units.ext (by simp)
  rw [← mul_inv_eq_iff_eq_mul, ← mapOver_conjIso_hom, hz]
  apply (baseChangeEquiv ℝ ℂ H).injective
  rw [baseChangeEquiv_mapOver, GaloisPoints.baseChangeEquiv_smul_symm_pointsHom,
    MulEquiv.apply_symm_apply]
  conv_rhs => rw [← hν]
  rw [Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

variable (ν g) in
/-- The 1-cocycle of `W_ℝ` with value `ν(z)` at `z ∈ ℂˣ` and value `g` at `j`. -/
private noncomputable def cocycleOfJ
    (hν : (conjIso g).hom ≫ CocharacterClass.scalarConjCocharacter Complex.conjAe ν = ν)
    (hg : baseChangeEquiv ℝ ℂ H (g * Complex.conjAe • g) = Cocharacter.pointsHom ℂ ν.hom (-1)) :
    CrossedCocycle ((MulDistribMulAction.toMulAut (ℂ ≃ₐ[ℝ] ℂ) (GaloisPoints ℝ H ℂ)).comp
      extension.rightHom) :=
  CrossedCocycle.ofSemidirectHom
    (lift ((SemidirectProduct.inl).comp <|
        (baseChangeEquiv ℝ ℂ H).symm.toMonoidHom.comp (Cocharacter.pointsHom ℂ ν.hom))
      ⟨g, Complex.conjAe⟩
      (by
        rw [pow_two]
        ext1
        · simpa using (MulEquiv.eq_symm_apply _).mpr hg
        · ext z
          simp)
      fun z ↦ by
        ext1
        · simpa using mul_conjAe_smul_pointsHom hν z
        · simp)
    (hom_ext (by ext z : 1; simp) (by simp))

variable (ν g) in
/-- The algebraic 1-cocycle `(ν, x)` of `W_ℝ` with `x(j) = g`, for a cocharacter `ν` and a point `g`
of `G(ℂ)` with `Ad(g) ∘ conj(ν) = ν` and `g · conj(g) = ν(-1)`. -/
noncomputable def algebraicCocycleOfJ
    (hν : (conjIso g).hom ≫ CocharacterClass.scalarConjCocharacter Complex.conjAe ν = ν)
    (hg : baseChangeEquiv ℝ ℂ H (g * Complex.conjAe • g) = Cocharacter.pointsHom ℂ ν.hom (-1)) :
    AlgebraicCocycle extension H :=
  have hz (z : ℂˣ) : cocycleOfJ ν g hν hg (includeComplex z) =
      (baseChangeEquiv ℝ ℂ H).symm (Cocharacter.pointsHom ℂ ν.hom z) := by
    simp [cocycleOfJ]
  have hj : cocycleOfJ ν g hν hg j = g := by simp [cocycleOfJ]
  have hc (z : ℂˣ) : (conjIso (cocycleOfJ ν g hν hg (includeComplex z))).hom ≫ ν = ν := by
    rw [hz, conjIso_def, MulEquiv.apply_symm_apply,
      Cocharacter.innerConjugationIso_pointsHom_comp]
  { cocharacter := ν
    cocycle := cocycleOfJ ν g hν hg
    baseChangeEquiv_cocycle_inl := fun z ↦ by
      rw [extension_inl, hz, MulEquiv.apply_symm_apply]
    conjIso_cocycle_comp := fun w ↦ by
      obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
      · rw [extension_rightHom, toGalois_includeComplex, CocharacterClass.scalarConjCocharacter_one,
          hc]
      · have hw : cocycleOfJ ν g hν hg (j * includeComplex z) =
            g * Complex.conjAe • cocycleOfJ ν g hν hg (includeComplex z) := by
          rw [CrossedCocycle.apply_mul, hj, MonoidHom.comp_apply, extension_rightHom, toGalois_j]
          rfl
        rw [hw, extension_rightHom, map_mul, toGalois_j, toGalois_includeComplex, mul_one,
          conjIso_mul, Iso.trans_hom, Category.assoc,
          ← GaloisPoints.scalarConjCocharacter_conjIso_hom_comp, hc, hν] }

@[simp]
theorem algebraicCocycleOfJ_cocharacter
    (hν : (conjIso g).hom ≫ CocharacterClass.scalarConjCocharacter Complex.conjAe ν = ν)
    (hg : baseChangeEquiv ℝ ℂ H (g * Complex.conjAe • g) = Cocharacter.pointsHom ℂ ν.hom (-1)) :
    (algebraicCocycleOfJ ν g hν hg).cocharacter = ν :=
  (rfl)

@[simp]
theorem algebraicCocycleOfJ_cocycle_j
    (hν : (conjIso g).hom ≫ CocharacterClass.scalarConjCocharacter Complex.conjAe ν = ν)
    (hg : baseChangeEquiv ℝ ℂ H (g * Complex.conjAe • g) = Cocharacter.pointsHom ℂ ν.hom (-1)) :
    (algebraicCocycleOfJ ν g hν hg).cocycle j = g := by
  simp [algebraicCocycleOfJ, cocycleOfJ]

end OfJ

/-- **Algebraic 1-cocycles of `W_ℝ`**: the pair `(ν, x)` is the same as the pair `(ν, x(j))` of a
cocharacter `ν` of `G_ℂ` and a point `g` of `G(ℂ)` with `Ad(g) ∘ conj(ν) = ν` and
`g · conj(g) = ν(-1)`. -/
noncomputable def algebraicCocycleEquiv (H : _root_.CommHopfAlgCat.{0} ℝ) :
    AlgebraicCocycle extension H ≃
      {p : (baseChange (K := ℂ) H ⟶ _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)) ×
          GaloisPoints ℝ H ℂ //
        (conjIso p.2).hom ≫ CocharacterClass.scalarConjCocharacter Complex.conjAe p.1 = p.1 ∧
          baseChangeEquiv ℝ ℂ H (p.2 * Complex.conjAe • p.2) =
            Cocharacter.pointsHom ℂ p.1.hom (-1)} where
  toFun b := ⟨(b.cocharacter, b.cocycle j), by
    simpa only [toGalois_j] using conjIso_cocycle_comp b j, baseChangeEquiv_cocycle_j_mul_smul b⟩
  invFun p := algebraicCocycleOfJ p.val.1 p.val.2 p.property.1 p.property.2
  left_inv b := algebraicCocycle_ext (algebraicCocycleOfJ_cocharacter _ _)
    (algebraicCocycleOfJ_cocycle_j _ _)
  right_inv p := Subtype.ext <| Prod.ext
    (algebraicCocycleOfJ_cocharacter p.property.1 p.property.2)
    (algebraicCocycleOfJ_cocycle_j p.property.1 p.property.2)

@[simp]
theorem coe_algebraicCocycleEquiv_apply {H : _root_.CommHopfAlgCat.{0} ℝ}
    (b : AlgebraicCocycle extension H) :
    (algebraicCocycleEquiv H b).val = (b.cocharacter, b.cocycle j) :=
  (rfl)

@[simp]
theorem algebraicCocycleEquiv_symm_apply {H : _root_.CommHopfAlgCat.{0} ℝ}
    {ν : baseChange (K := ℂ) H ⟶ _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)}
    {g : GaloisPoints ℝ H ℂ}
    (h : (conjIso g).hom ≫ CocharacterClass.scalarConjCocharacter Complex.conjAe ν = ν ∧
      baseChangeEquiv ℝ ℂ H (g * Complex.conjAe • g) = Cocharacter.pointsHom ℂ ν.hom (-1)) :
    (algebraicCocycleEquiv H).symm ⟨(ν, g), h⟩ = algebraicCocycleOfJ ν g h.1 h.2 :=
  (rfl)

/-- Two algebraic 1-cocycles `(ν, x)` and `(ν', x')` of `W_ℝ` have the same class in `B(ℝ, G)`
exactly when some `g` in `G(ℂ)` satisfies `ν' = Ad(g) ∘ ν` and `x'(j) = g x(j) conj(g)⁻¹`. -/
theorem mk_eq_mk_iff {H : _root_.CommHopfAlgCat.{0} ℝ} {b c : AlgebraicCocycle extension H} :
    (AlgebraicH1.mk b : KottwitzSet H) = AlgebraicH1.mk c ↔
      ∃ g : GaloisPoints ℝ H ℂ, (conjIso g).hom ≫ b.cocharacter = c.cocharacter ∧
        g * b.cocycle j * (Complex.conjAe • g)⁻¹ = c.cocycle j := by
  have hj (g : GaloisPoints ℝ H ℂ) :
      (g • b).cocycle j = g * b.cocycle j * (Complex.conjAe • g)⁻¹ := by
    rw [AlgebraicCocycle.smul_cocycle, CrossedCocycle.smul_apply, MonoidHom.comp_apply,
      extension_rightHom, toGalois_j]
    rfl
  refine AlgebraicH1.mk_eq_mk_iff.trans (exists_congr fun g ↦ ⟨?_, fun h ↦ ?_⟩)
  · rintro rfl
    exact ⟨(b.smul_cocharacter g).symm, (hj g).symm⟩
  · exact algebraicCocycle_ext ((b.smul_cocharacter g).trans h.1) ((hj g).trans h.2)

end WeilGroupReal

namespace WeilGroupComplex

/-- **Kottwitz's set `B(ℂ, G)`** of the affine group `G` over `ℂ` with coordinate Hopf algebra `H`:
the classes of algebraic 1-cocycles of the Weil group of `ℂ` in `G(ℂ)`. -/
abbrev KottwitzSet (H : _root_.CommHopfAlgCat.{0} ℂ) : Type :=
  AlgebraicH1 extension H

/-- The relation `x(z) = ν(z)` for `z ∈ ℂˣ`. -/
@[simp]
theorem baseChangeEquiv_cocycle {H : _root_.CommHopfAlgCat.{0} ℂ}
    (b : AlgebraicCocycle extension H) (z : WeilGroupComplex) :
    baseChangeEquiv ℂ ℂ H (b.cocycle z) = Cocharacter.pointsHom ℂ b.cocharacter.hom z := by
  rw [← b.baseChangeEquiv_cocycle_inl, extension_inl]

/-- The values of an algebraic 1-cocycle `(ν, x)` of `W_ℂ` centralize `ν`. -/
@[simp]
theorem conjIso_cocycle_comp {H : _root_.CommHopfAlgCat.{0} ℂ}
    (b : AlgebraicCocycle extension H) (z : WeilGroupComplex) :
    (conjIso (b.cocycle z)).hom ≫ b.cocharacter = b.cocharacter := by
  simpa only [extension_rightHom, CocharacterClass.scalarConjCocharacter_one] using
    b.conjIso_cocycle_comp z

/-- The Newton map identifies `B(ℂ, G)` with the conjugacy classes of cocharacters of `G`. -/
noncomputable def kottwitzSetEquiv (H : _root_.CommHopfAlgCat.{0} ℂ) :
    KottwitzSet H ≃ CocharacterClass (baseChange (K := ℂ) H) :=
  Equiv.ofBijective AlgebraicH1.newton AlgebraicH1.newton_bijective

@[simp]
theorem kottwitzSetEquiv_apply {H : _root_.CommHopfAlgCat.{0} ℂ} (c : KottwitzSet H) :
    kottwitzSetEquiv H c = AlgebraicH1.newton c :=
  (rfl)

@[simp]
theorem kottwitzSetEquiv_symm_ofHom {H : _root_.CommHopfAlgCat.{0} ℂ}
    (ν : baseChange (K := ℂ) H ⟶ _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)) :
    (kottwitzSetEquiv H).symm (CocharacterClass.ofHom ν) =
      AlgebraicH1.mk (AlgebraicCocycle.ofCocharacter ν) := by
  rw [Equiv.symm_apply_eq, kottwitzSetEquiv_apply, AlgebraicH1.newton_mk,
    AlgebraicCocycle.ofCocharacter_cocharacter]

end WeilGroupComplex

end TauCeti.ClassFieldTheory
