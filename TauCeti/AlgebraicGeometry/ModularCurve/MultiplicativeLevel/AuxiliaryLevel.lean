/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Universal.Marking
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Descent of arithmetic modular forms from an auxiliary level

Let `f` be a weak arithmetic modular form of weight `k` on `Γ₁(N)` over a ring `K`. For `M ≥ 1` it
gives a form of level `N * M`, whose value at a curve marked by `μ_{NM}` is the value of `f` at the
restriction of the marking to `μ_N`. This file proves that for `M` prime to `N` and invertible in
`K` this identifies the forms of level `N` with the forms `g` of level `N * M` which satisfy a
descent condition: `g(E, β) = g(E, β')` whenever `β` and `β'` have the same restriction to `μ_N`.
At small levels, where `μ_N`-marked curves can have automorphisms and `Y₁(N)` is not a fine moduli
space, this reduces the study of modular forms to a rigid auxiliary level.

## The proof

A curve `(E, α)` marked by `μ_N` over `A` acquires a marking of level `N * M` which restricts to `α`
over a faithfully flat `A`-algebra `B`: glue `α` with a marking by `μ_M`, which exists over a finite
étale cover. The descent condition says that the values of `g` at all such markings, over all
`A`-algebras, agree after passage to tensor products, so they come from one element of `A`. This
element is the value at `(E, α)` of the descended form.

Over an algebraically closed field `K` in which `N` is invertible too, the descent condition need
only be checked for marked curves over `K` itself
(`IsWeakArithmeticForm.apply_eq_of_forall_apply_eq`). For the same reason a form over a field is
determined by its values over an algebraically closed extension: marked curves come from reduced
finitely generated algebras, whose elements are determined by their values at points.

Over a field, a form of level `N` satisfies the conditions at the cusps exactly when the form of
level `N * M` which it gives does. So arithmetic modular forms and cusp forms descend by the same
criterion.

## Main results

* `TauCeti.IsWeakArithmeticForm.exists_apply_restrict_eq`: descent from level `N * M` to level `N`.
* `TauCeti.IsWeakArithmeticForm.eq_of_apply_restrict_eq`: a form of level `N` is determined by its
  values at the restrictions of markings of level `N * M`.
* `TauCeti.weakArithmeticFormsRestrict_injective` and
  `TauCeti.mem_range_weakArithmeticFormsRestrict_iff`: the forms of level `N` are the forms of level
  `N * M` which satisfy the descent condition.
* `TauCeti.mem_range_arithmeticFormsRestrict_iff` and
  `TauCeti.mem_range_arithmeticCuspFormsRestrict_iff`: the same for arithmetic modular forms and
  for arithmetic cusp forms over a field.
* `TauCeti.IsWeakArithmeticForm.eq_of_forall_apply_eq`,
  `TauCeti.IsWeakArithmeticForm.eq_of_forall_ofPoint_eq`: a form over a field `K` in which `N` is
  nonzero is determined by its values over one algebraically closed field `L ⊇ K`.
* `TauCeti.IsWeakArithmeticForm.apply_eq_of_forall_apply_eq`: over an algebraically closed field in
  which `N` and `M` are nonzero the descent condition may be checked at points.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4.
-/

public section

open CategoryTheory AlgebraicGeometry WeierstrassCurve TauCeti.WeierstrassCurve
open TauCeti.GroupScheme TauCeti.MuMarkedWeierstrassCurve
open scoped MonoidalCategory TensorProduct

universe u

namespace TauCeti

variable {K : Type u} [CommRing K] {N M : ℕ} [NeZero N] [NeZero M] {k : ℤ}

/-! ### Descent -/

/-- **Every marked curve lifts to an auxiliary level after a faithfully flat base change.** Let `M`
be prime to `N`. For a `μ_N`-marked curve `X` over a `K`-algebra `A` in which `M` is invertible
there are a faithfully flat `A`-algebra `B` and a marked curve of level `N * M` over `B` whose
restriction to level `N` is the base change of `X`. -/
theorem MuMarkedWeierstrassCurve.exists_restrict_eq_map (h : N.Coprime M)
    (A : CommAlgCat.{u} K) (hM : IsUnit (M : A)) (X : MuMarkedWeierstrassCurve A N) :
    ∃ (B : CommAlgCat.{u} K) (φ : A →ₐ[K] B) (Y : MuMarkedWeierstrassCurve B (N * M)),
      (φ : A →+* B).FaithfullyFlat ∧ Y.restrict (dvd_mul_right N M) = X.map φ := by
  obtain ⟨B, _, _, _, _, Z, -, _, hZ, -⟩ := X.curve.exists_universal_marking (M := M) K hM
  obtain ⟨Y, hY, -⟩ := MuMarkedWeierstrassCurve.exists_restrict_eq h (X.map (algebraMap A B)) Z
    ((X.map_curve _).trans hZ.symm)
  refine ⟨.of K B, IsScalarTower.toAlgHom K A B, Y, ?_, ?_⟩
  · rw [IsScalarTower.coe_toAlgHom]
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr ‹_›
  · rw [hY, IsScalarTower.coe_toAlgHom]

variable {g : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A (N * M) → A}

-- Let `φ : A →ₐ[K] B` and `φ' : A →ₐ[K] B'`, and let `Y` and `Y'` be marked curves of level `N * M`
-- over `B` and `B'` whose restrictions are the base changes of `X`. If `g` depends only on
-- restrictions, its values at `Y` and `Y'` agree in `B ⊗[A] B'`.
private theorem tmul_one_eq_one_tmul (hg : IsWeakArithmeticForm k g)
    (hinv : ∀ (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A (N * M)),
      Y.restrict (dvd_mul_right N M) = Y'.restrict (dvd_mul_right N M) → g A Y = g A Y')
    {A B B' : CommAlgCat.{u} K} [Algebra A B] [Algebra A B'] [IsScalarTower K A B]
    [IsScalarTower K A B'] {X : MuMarkedWeierstrassCurve A N}
    {Y : MuMarkedWeierstrassCurve B (N * M)} {Y' : MuMarkedWeierstrassCurve B' (N * M)}
    (hY : Y.restrict (dvd_mul_right N M) = X.map (algebraMap A B))
    (hY' : Y'.restrict (dvd_mul_right N M) = X.map (algebraMap A B')) :
    g B Y ⊗ₜ[A] (1 : B') = (1 : B) ⊗ₜ[A] g B' Y' := by
  let i : B →ₐ[K] B ⊗[A] B' := Algebra.TensorProduct.includeLeft
  let i' : B' →ₐ[K] B ⊗[A] B' := (Algebra.TensorProduct.includeRight (R := A)).restrictScalars K
  have hii' : (i : B →+* B ⊗[A] B').comp (algebraMap A B) =
      (i' : B' →+* B ⊗[A] B').comp (algebraMap A B') := by
    ext a
    simp [i, i']
  have h := hinv (.of K (B ⊗[A] B')) (Y.map i) (Y'.map i') (by
    rw [restrict_map, restrict_map, hY, hY', MuMarkedWeierstrassCurve.map_map,
      MuMarkedWeierstrassCurve.map_map, hii'])
  rw [hg.apply_map (B := .of K (B ⊗[A] B')) i, hg.apply_map (B := .of K (B ⊗[A] B')) i'] at h
  simpa only [i, i', Algebra.TensorProduct.includeLeft_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply] using h

-- For a form `g` of level `N * M` which depends only on restrictions, and a marked curve `X` of
-- level `N`, the value which `g` takes at the lifts of `X` to level `N * M` over `A`-algebras
-- descends to `A`.
private theorem existsUnique_apply_eq (h : N.Coprime M) (hM : IsUnit (M : K))
    (hg : IsWeakArithmeticForm k g)
    (hinv : ∀ (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A (N * M)),
      Y.restrict (dvd_mul_right N M) = Y'.restrict (dvd_mul_right N M) → g A Y = g A Y')
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    ∃! a : A, ∀ (B : CommAlgCat.{u} K) (φ : A →ₐ[K] B) (Y : MuMarkedWeierstrassCurve B (N * M)),
      Y.restrict (dvd_mul_right N M) = X.map φ → φ a = g B Y := by
  obtain ⟨B₀, φ₀, Y₀, hφ₀, hY₀⟩ := exists_restrict_eq_map h A
    (by simpa using hM.map (algebraMap K A)) X
  algebraize [(φ₀ : A →+* B₀)]
  have : IsScalarTower K A B₀ := .of_algebraMap_eq fun x ↦ (φ₀.commutes x).symm
  obtain ⟨a, ha⟩ : ∃ a, φ₀ a = g B₀ Y₀ :=
    (Algebra.IsEffective.of_faithfullyFlat A B₀ _).mp <|
      (Algebra.TensorProduct.includeLeftSubRight_apply _).trans <| sub_eq_zero.mpr <|
        tmul_one_eq_one_tmul hg hinv hY₀ hY₀
  refine ⟨a, fun B φ Y hY ↦ ?_, fun a' ha' ↦ hφ₀.injective ((ha' B₀ φ₀ Y₀ hY₀).trans ha.symm)⟩
  -- the claim may be checked in `B₀ ⊗[A] B`, which is faithfully flat over `B`
  algebraize [(φ : A →+* B)]
  have : IsScalarTower K A B := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B₀) B ?_
  calc (1 : B₀) ⊗ₜ[A] φ a = φ₀ a ⊗ₜ[A] (1 : B) :=
        (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm
    _ = 1 ⊗ₜ[A] g B Y := ha ▸ tmul_one_eq_one_tmul hg hinv hY₀ hY

/-- **Descent of weak arithmetic modular forms from an auxiliary level.** Let `M` be prime to `N`
and invertible in `K`. A weak arithmetic modular form `g` of level `N * M` whose value at a marked
curve depends only on the restriction of the marking to `μ_N` comes from a form of level `N`. -/
theorem IsWeakArithmeticForm.exists_apply_restrict_eq (h : N.Coprime M) (hM : IsUnit (M : K))
    (hg : IsWeakArithmeticForm k g)
    (hinv : ∀ (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A (N * M)),
      Y.restrict (dvd_mul_right N M) = Y'.restrict (dvd_mul_right N M) → g A Y = g A Y') :
    ∃ f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A, IsWeakArithmeticForm k f ∧
      ∀ (A : CommAlgCat.{u} K) (Y : MuMarkedWeierstrassCurve A (N * M)),
        f A (Y.restrict (dvd_mul_right N M)) = g A Y := by
  choose f hf huniq using existsUnique_apply_eq h hM hg hinv
  refine ⟨f, ⟨fun A ↦ hasWeight_iff.mpr fun C X ↦ ?_, fun {A B} φ X ↦ ?_⟩, fun A Y ↦ ?_⟩
  · refine (huniq A (C • X) _ fun B φ Y hY ↦ ?_).symm
    have hY' := hf A X B φ ((C.map (φ : A →+* B))⁻¹ • Y) (by
      rw [restrict_smul, hY, MuMarkedWeierstrassCurve.map_variableChange, inv_smul_smul])
    have hu : φ ↑(C.u ^ (-k)) * ↑((C.map (φ : A →+* B)).u ^ k) = 1 := by
      simp [VariableChange.map, ← map_zpow, ← map_mul]
    rw [map_mul, hY', (hg.hasWeight B).apply_inv_smul, ← mul_assoc, hu, one_mul]
  · exact (huniq B (X.map φ) _ fun D ψ Y hY ↦ hf A X D (ψ.comp φ) Y (by
      rw [hY, MuMarkedWeierstrassCurve.map_map, AlgHom.comp_toRingHom])).symm
  · exact hf A _ A (.id K A) Y (MuMarkedWeierstrassCurve.map_id _).symm

/-- **A weak arithmetic modular form of level `N` is determined by its values at the restrictions of
markings of level `N * M`**, for `M` prime to `N` and invertible in `K`. -/
theorem IsWeakArithmeticForm.eq_of_apply_restrict_eq (h : N.Coprime M) (hM : IsUnit (M : K))
    {f f' : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) (hf' : IsWeakArithmeticForm k f')
    (hff' : ∀ (A : CommAlgCat.{u} K) (Y : MuMarkedWeierstrassCurve A (N * M)),
      f A (Y.restrict (dvd_mul_right N M)) = f' A (Y.restrict (dvd_mul_right N M))) : f = f' := by
  funext A X
  obtain ⟨B, φ, Y, hφ, hY⟩ := exists_restrict_eq_map h A
    (by simpa using hM.map (algebraMap K A)) X
  refine hφ.injective ?_
  simpa only [hY, hf.apply_map, hf'.apply_map, RingHom.coe_coe] using hff' B Y

/-- Restriction of forms from level `N` to level `N * M` is injective, for `M` prime to `N` and
invertible in `K`. -/
theorem weakArithmeticFormsRestrict_injective (h : N.Coprime M) (hM : IsUnit (M : K)) (k : ℤ) :
    Function.Injective (weakArithmeticFormsRestrict K (dvd_mul_right N M) k) := fun f f' hff' ↦
  Subtype.ext <| (mem_weakArithmeticForms.mp f.property).eq_of_apply_restrict_eq h hM
    (mem_weakArithmeticForms.mp f'.property) fun A Y ↦ by
      simpa only [coe_weakArithmeticFormsRestrict] using congrArg (fun F ↦ F.val A Y) hff'

/-- **The forms of level `N` inside those of level `N * M`**, for `M` prime to `N` and invertible in
`K`: a form of level `N * M` is the restriction of a form of level `N` exactly when its value at a
marked curve depends only on the restriction of the marking to `μ_N`. -/
theorem mem_range_weakArithmeticFormsRestrict_iff (h : N.Coprime M) (hM : IsUnit (M : K))
    {g : weakArithmeticForms K (N * M) k} :
    g ∈ LinearMap.range (weakArithmeticFormsRestrict K (dvd_mul_right N M) k) ↔
      ∀ (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A (N * M)),
        Y.restrict (dvd_mul_right N M) = Y'.restrict (dvd_mul_right N M) →
          g.val A Y = g.val A Y' := by
  constructor
  · rintro ⟨f, rfl⟩ A Y Y' hY
    simp only [coe_weakArithmeticFormsRestrict, hY]
  · intro hinv
    obtain ⟨f, hf, hfg⟩ :=
      (mem_weakArithmeticForms.mp g.property).exists_apply_restrict_eq h hM hinv
    refine ⟨⟨f, mem_weakArithmeticForms.mpr hf⟩, Subtype.ext ?_⟩
    rw [coe_weakArithmeticFormsRestrict]
    exact funext₂ hfg

/-! ### Descent of the conditions at the cusps -/

section Cusps

variable {K : Type u} [Field K] [NeZero (N : K)] [NeZero ((N * M : ℕ) : K)]

/-- Restriction of arithmetic modular forms from level `N` to level `N * M` is injective, for `M`
prime to `N`. -/
theorem arithmeticFormsRestrict_injective (h : N.Coprime M) (k : ℤ) :
    Function.Injective (arithmeticFormsRestrict K (dvd_mul_right N M) k) := fun f f' hff' ↦
  Subtype.ext <|
    (mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm.eq_of_apply_restrict_eq h
      ((NeZero.ne ((N * M : ℕ) : K)).isUnit.natCast_of_dvd (Nat.dvd_mul_left M N))
      (mem_arithmeticForms.mp f'.property).toIsWeakArithmeticForm fun A Y ↦ by
      simpa only [coe_arithmeticFormsRestrict] using congrArg (fun F ↦ F.val A Y) hff'

/-- Restriction of arithmetic cusp forms from level `N` to level `N * M` is injective, for `M` prime
to `N`. -/
theorem arithmeticCuspFormsRestrict_injective (h : N.Coprime M) (k : ℤ) :
    Function.Injective (arithmeticCuspFormsRestrict K (dvd_mul_right N M) k) := fun f f' hff' ↦
  Subtype.ext <|
    (mem_arithmeticCuspForms.mp f.property).toIsWeakArithmeticForm.eq_of_apply_restrict_eq h
      ((NeZero.ne ((N * M : ℕ) : K)).isUnit.natCast_of_dvd (Nat.dvd_mul_left M N))
      (mem_arithmeticCuspForms.mp f'.property).toIsWeakArithmeticForm fun A Y ↦ by
      simpa only [coe_arithmeticCuspFormsRestrict] using congrArg (fun F ↦ F.val A Y) hff'

/-- **The arithmetic modular forms of level `N` inside those of level `N * M`**, for `M` prime to
`N`: an arithmetic modular form of level `N * M` is the restriction of one of level `N` exactly when
its value at a marked curve depends only on the restriction of the marking to `μ_N`. There is no
further condition at the cusps. -/
theorem mem_range_arithmeticFormsRestrict_iff (h : N.Coprime M)
    {g : arithmeticForms K (N * M) k} :
    g ∈ LinearMap.range (arithmeticFormsRestrict K (dvd_mul_right N M) k) ↔
      ∀ (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A (N * M)),
        Y.restrict (dvd_mul_right N M) = Y'.restrict (dvd_mul_right N M) →
          g.val A Y = g.val A Y' := by
  constructor
  · rintro ⟨f, rfl⟩ A Y Y' hY
    simp only [coe_arithmeticFormsRestrict, hY]
  · intro hinv
    have hg := mem_arithmeticForms.mp g.property
    obtain ⟨f, hf, hfg⟩ := hg.toIsWeakArithmeticForm.exists_apply_restrict_eq h
      ((NeZero.ne ((N * M : ℕ) : K)).isUnit.natCast_of_dvd (Nat.dvd_mul_left M N)) hinv
    have hfg := funext₂ hfg
    exact ⟨⟨f, mem_arithmeticForms.mpr <|
      (hf.isArithmeticForm_comp_restrict_iff (dvd_mul_right N M)).mp (hfg ▸ hg)⟩,
      Subtype.ext ((coe_arithmeticFormsRestrict _ _).trans hfg)⟩

/-- **The arithmetic cusp forms of level `N` inside those of level `N * M`**, for `M` prime to `N`:
an arithmetic cusp form of level `N * M` is the restriction of one of level `N` exactly when its
value at a marked curve depends only on the restriction of the marking to `μ_N`. -/
theorem mem_range_arithmeticCuspFormsRestrict_iff (h : N.Coprime M)
    {g : arithmeticCuspForms K (N * M) k} :
    g ∈ LinearMap.range (arithmeticCuspFormsRestrict K (dvd_mul_right N M) k) ↔
      ∀ (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A (N * M)),
        Y.restrict (dvd_mul_right N M) = Y'.restrict (dvd_mul_right N M) →
          g.val A Y = g.val A Y' := by
  constructor
  · rintro ⟨f, rfl⟩ A Y Y' hY
    simp only [coe_arithmeticCuspFormsRestrict, hY]
  · intro hinv
    have hg := mem_arithmeticCuspForms.mp g.property
    obtain ⟨f, hf, hfg⟩ := hg.toIsWeakArithmeticForm.exists_apply_restrict_eq h
      ((NeZero.ne ((N * M : ℕ) : K)).isUnit.natCast_of_dvd (Nat.dvd_mul_left M N)) hinv
    have hfg := funext₂ hfg
    exact ⟨⟨f, mem_arithmeticCuspForms.mpr <|
      (hf.isArithmeticCuspForm_comp_restrict_iff (dvd_mul_right N M)).mp (hfg ▸ hg)⟩,
      Subtype.ext ((coe_arithmeticCuspFormsRestrict _ _).trans hfg)⟩

end Cusps

/-! ### Values at points -/

section Points

variable {K : Type u} [Field K]

-- The universal marking of level `M` of a Weierstrass curve over a reduced finitely generated
-- algebra over a field `K` lives over an algebra of the same kind.
private theorem exists_universal_marking_isReduced (hM : (M : K) ≠ 0) (R : CommAlgCat.{u} K)
    [IsReduced R] [Algebra.FiniteType K R] (V : WeierstrassCurve R) [V.IsElliptic] :
    ∃ (R' : CommAlgCat.{u} K) (ρ : R →ₐ[K] R') (Z : MuMarkedWeierstrassCurve R' M),
      IsReduced R' ∧ Algebra.FiniteType K R' ∧ Z.curve = V.map ρ ∧
      ∀ (A : CommAlgCat.{u} K) (ψ : R →ₐ[K] A) (Z' : MuMarkedWeierstrassCurve A M),
        Z'.curve = V.map ψ → ∃ χ : R' →ₐ[K] A, χ.comp ρ = ψ ∧ Z.map χ = Z' := by
  obtain ⟨R', _, _, _, _, Z, _, -, hZ, huniv⟩ := V.exists_universal_marking (M := M) K
    (by simpa using (IsUnit.mk0 _ hM).map (algebraMap K R))
  exact ⟨.of K R', IsScalarTower.toAlgHom K R R', Z, isReduced_of_smooth R R',
    .trans (S := R) ‹_› inferInstance, by rw [hZ, IsScalarTower.coe_toAlgHom],
    fun A ψ Z' hZ' ↦ (huniv A ψ Z' hZ').exists⟩

/-- **Dependence on the restricted marking only may be checked at points.** Let `K` be algebraically
closed and `N` and `M` coprime and nonzero in `K`. If the value of a weak arithmetic modular form of
level `N * M` at a marked curve over `K` depends only on the restriction of the marking to `μ_N`,
then so does its value at a marked curve over every `K`-algebra. -/
theorem IsWeakArithmeticForm.apply_eq_of_forall_apply_eq [IsAlgClosed K] (h : N.Coprime M)
    (hN : (N : K) ≠ 0) (hM : (M : K) ≠ 0)
    {g : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A (N * M) → A}
    (hg : IsWeakArithmeticForm k g)
    (hK : ∀ Y Y' : MuMarkedWeierstrassCurve K (N * M),
      Y.restrict (dvd_mul_right N M) = Y'.restrict (dvd_mul_right N M) →
        g (.of K K) Y = g (.of K K) Y')
    (A : CommAlgCat.{u} K) (Y Y' : MuMarkedWeierstrassCurve A (N * M))
    (hY : Y.restrict (dvd_mul_right N M) = Y'.restrict (dvd_mul_right N M)) :
    g A Y = g A Y' := by
  -- the universal pair of markings of level `N * M` with the same restriction lives over a reduced
  -- finitely generated `K`-algebra `R₂`, whose elements are determined by their values at points
  obtain ⟨R, _, _, _, _, V, _, φ, hφ, hφK⟩ :=
    Y.curve.exists_isReduced_map_eq (algebraMap K A)
  obtain ⟨R₁, ρ₁, Z₁, _, _, -, huniv₁⟩ := exists_universal_marking_isReduced (M := N * M)
    (by simp [hN, hM]) (.of K R) V
  obtain ⟨χ₁, -, rfl⟩ := huniv₁ A { φ with commutes' := RingHom.congr_fun hφK } Y hφ.symm
  obtain ⟨R₂, ρ₂, Z₂, _, _, hZ₂, huniv₂⟩ := exists_universal_marking_isReduced hM R₁ Z₁.curve
  obtain ⟨χ₂, rfl, hχ₂⟩ := huniv₂ A χ₁ (Y'.restrict (dvd_mul_left M N))
    (by simpa using (congrArg curve hY).symm)
  -- the universal pair is `Z₁.map ρ₂` and `Z`
  obtain ⟨Z, hZN, hZM⟩ := MuMarkedWeierstrassCurve.exists_restrict_eq h
    ((Z₁.map ρ₂).restrict (dvd_mul_right N M)) Z₂ (by simp [hZ₂])
  have hZ : g R₂ (Z₁.map ρ₂) = g R₂ Z := by
    refine eq_of_forall_algHom_apply_eq (k := K) (K := K) fun f ↦ ?_
    rw [← hg.apply_map (B := .of K K) f, ← hg.apply_map (B := .of K K) f]
    exact hK _ _ (by rw [restrict_map _ (Z₁.map _), restrict_map _ Z, hZN])
  have hZ' : Z.map χ₂ = Y' := by
    refine eq_of_restrict_eq h ?_ ?_
    · rw [restrict_map, hZN, ← restrict_map, MuMarkedWeierstrassCurve.map_map, ← hY,
        AlgHom.comp_toRingHom]
    · rw [restrict_map, hZM, hχ₂]
  rw [← hZ', hg.apply_map χ₂ Z, ← hZ, ← hg.apply_map χ₂, MuMarkedWeierstrassCurve.map_map,
    AlgHom.comp_toRingHom]

/-- **Weak arithmetic modular forms are determined by their values at points.** Let `N` be nonzero
in the field `K`, and `L ⊇ K` algebraically closed. Two forms over `K` which agree at the marked
curves over `L` are equal. -/
theorem IsWeakArithmeticForm.eq_of_forall_apply_eq {L : Type u} [Field L] [Algebra K L]
    [IsAlgClosed L] (hN : (N : K) ≠ 0)
    {f g : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) (hg : IsWeakArithmeticForm k g)
    (h : ∀ X : MuMarkedWeierstrassCurve L N, f (.of K L) X = g (.of K L) X) : f = g := by
  funext A X
  -- `X` comes from a marked curve over a reduced finitely generated `K`-algebra `R₁`
  obtain ⟨R, _, _, _, _, V, _, φ, hφ, hφK⟩ := X.curve.exists_isReduced_map_eq (algebraMap K A)
  obtain ⟨R₁, _, Z, _, _, -, huniv⟩ := exists_universal_marking_isReduced hN (.of K R) V
  obtain ⟨χ, -, rfl⟩ := huniv A { φ with commutes' := RingHom.congr_fun hφK } X hφ.symm
  rw [hf.apply_map, hg.apply_map]
  refine congrArg χ (eq_of_forall_algHom_apply_eq (k := K) (K := L) fun ψ ↦ ?_)
  rw [← hf.apply_map (B := .of K L) ψ, ← hg.apply_map (B := .of K L) ψ, h]

/-- **Weak arithmetic modular forms are determined by their values at pointed curves.** Let `L ⊇ K`
be algebraically closed, and fix a primitive section `ζ` of `μ_N` over `L`. Two forms over `K` are
equal if they agree at the marked curves given by the elliptic curves over `L` with a point of exact
order `N`. -/
theorem IsWeakArithmeticForm.eq_of_forall_ofPoint_eq {L : Type u} [Field L] [Algebra K L]
    [IsAlgClosed L] [DecidableEq L] {ζ : 𝟙_ (Over (Spec (.of L))) ⟶ (mu (Spec (.of L)) N).X}
    (hζ : IsPrimitiveSection ζ)
    {f g : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) (hg : IsWeakArithmeticForm k g)
    (h : ∀ X : PointedWeierstrassCurve.exactOrder L N,
      f (.of K L) (ofPoint hζ X) = g (.of K L) (ofPoint hζ X)) : f = g := by
  have hN : (N : K) ≠ 0 := fun h0 ↦
    hζ.isUnit_natCast.ne_zero (by rw [← map_natCast (algebraMap K L), h0, map_zero])
  exact hf.eq_of_forall_apply_eq hN hg ((ofPoint_bijective hζ).surjective.forall.mpr h)

end Points

end TauCeti
