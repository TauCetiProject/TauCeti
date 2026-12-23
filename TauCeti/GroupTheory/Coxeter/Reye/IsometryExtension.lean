/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import TauCeti.GroupTheory.Coxeter.Reye.Lattice

/-!
# Isometries of the Reye lattice extend to the lattice of the sequence

Let `s` be an isotropic 10-sequence for a `ℤ`-valued bilinear form `B` on `M`
(`LinearMap.BilinForm.IsotropicTenSequence`), let `L` be the lattice spanned by `f₁, …, f₁₀` and
`δ`, which is the whole numerical lattice `U ⊕ E₈(-1)` in the geometric application, and let
`R = ℤβ₀ ⊕ ⋯ ⊕ ℤβ₉ ⊆ L` be its Reye lattice, of index two. This file proves that **every isometry
of `R` extends uniquely to an isometry of `L`**, and that the isometries of `L` arising in this
way are exactly those mapping `R` onto itself.

In the language of discriminant forms, `R ≅ U ⊕ E₇(-1) ⊕ ⟨-2⟩` has discriminant group
`R^∨ / R ≅ (ℤ/2)²`, whose discriminant quadratic form takes the values `0, 1/2, 3/2, 0` modulo
`2ℤ`, and the over-lattice `L` corresponds to the unique nonzero isotropic element. An isometry
of `R` preserves the discriminant form, hence that element, hence `L`. Here the argument is run
inside `R / 2R = F₂¹⁰` without leaving `M`:

* the reduction `R → F₂¹⁰` in the coordinates of the roots
  (`LinearMap.BilinForm.IsotropicTenSequence.toReyeReduction`) is surjective with kernel `2R`,
  carries the intersection form modulo `2` to the polar form of the quadratic form
  `TauCeti.reyeQuadratic`, and carries half the norm `x · x / 2` modulo `2` to `reyeQuadratic`
  itself;
* consequently the vectors of `2L` are exactly the vectors of `R` with even pairing against all
  of `R` and norm divisible by `4`
  (`LinearMap.BilinForm.IsotropicTenSequence.exists_two_smul_eq_iff`): modulo `2R` they form the
  line spanned by the radical vector `u` of the polar form, the only nonzero radical vector with
  `q(u) = 0`;
* both conditions are invariant under isometries of `R`, so an isometry `g` of `R` maps `2L` into
  itself, and `x ↦ g(2x) / 2` is the extension.

As elsewhere for isotropic 10-sequences, `M` is an arbitrary `ℤ`-module and `B` an arbitrary
`ℤ`-valued bilinear form: no symmetry, nondegeneracy or rational ambient space is assumed, which
is why the over-lattice theory of `TauCeti.LinearAlgebra.IntegralLattice.Overlattice` is not used
and the discriminant-form argument is replaced by the computation in `R / 2R`.

## Main definitions

* `LinearMap.BilinForm.IsotropicTenSequence.toReyeReduction`: the reduction of the Reye lattice
  modulo `2`, in the coordinates of its basis of roots.
* `LinearMap.BilinForm.IsotropicTenSequence.extendIsometry`: the extension of isometries of `R` to
  isometries of `L`, as a group homomorphism.
* `LinearMap.BilinForm.IsotropicTenSequence.extendIsometryEquiv`: the isomorphism of the isometry
  group of `R` with the stabilizer of `R` in the isometry group of `L`.

## Main results

* `LinearMap.BilinForm.IsotropicTenSequence.polar_reyeQuadratic_toReyeReduction` and
  `LinearMap.BilinForm.IsotropicTenSequence.reyeQuadratic_toReyeReduction`: the reduction is
  compatible with the intersection form and with half the norm.
* `LinearMap.BilinForm.IsotropicTenSequence.exists_two_smul_eq_iff`: the description of `2L`
  inside `R`.
* `LinearMap.BilinForm.IsotropicTenSequence.extendIsometry_inclusion` and
  `LinearMap.BilinForm.IsotropicTenSequence.eq_extendIsometry_iff`: `extendIsometry g` extends
  `g`, and is its only extension.
* `LinearMap.BilinForm.IsotropicTenSequence.range_extendIsometry`: the extensions are exactly the
  isometries of `L` preserving `R`.
* `LinearMap.BilinForm.IsotropicTenSequence.extendIsometry_reyeAction`: on the reflection group of
  `R` the extension is the action of the T246 Coxeter group on `L`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math. USSR
  Izv. 14 (1980), 103–167, §1.4, for over-lattices and isotropic subgroups of the discriminant
  form.
* F. Cossec, I. Dolgachev, *On automorphisms of nodal Enriques surfaces*, Bull. Amer. Math. Soc.
  12 (1985), 247–249, §2.
* C. Peters, H. Sterk, *On K3 double planes covering Enriques surfaces*, Math. Ann. 376 (2020),
  1599–1628, Appendix A.2, Lemma A.5.
-/

public section

open Module Submodule QuadraticMap TauCeti
open scoped Pointwise

namespace LinearMap.BilinForm.IsotropicTenSequence

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M} (s : IsotropicTenSequence B)

/-! ### Reduction of the Reye lattice modulo two -/

/-- **The reduction of the Reye lattice modulo two**, `R → R / 2R = F₂¹⁰`, in the coordinates of
its basis of roots `β₀, …, β₉`: the `i`-th coordinate of `x` is the `βᵢ`-coefficient of `x`
modulo `2`. It is surjective (`toReyeReduction_surjective`) with kernel `2R`
(`toReyeReduction_eq_zero_iff`). -/
noncomputable def toReyeReduction : s.reyeLattice →ₗ[ℤ] ReyeReduction :=
  LinearMap.pi fun i ↦ (Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ s.reyeBasis.coord i

/-- The `i`-th coordinate of the reduction is the `βᵢ`-coefficient modulo `2`. -/
@[simp]
theorem toReyeReduction_apply (x : s.reyeLattice) (i : Fin 10) :
    s.toReyeReduction x i = (s.reyeBasis.repr x i : ZMod 2) := by
  simp [toReyeReduction]

/-- The root `βᵢ` reduces to the coordinate vector `eᵢ`. -/
@[simp]
theorem toReyeReduction_reyeBasis (i : Fin 10) :
    s.toReyeReduction (s.reyeBasis i) = Pi.single i 1 := by
  funext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The reduction of the Reye lattice modulo two is surjective. -/
theorem toReyeReduction_surjective : Function.Surjective s.toReyeReduction := by
  intro y
  refine ⟨∑ i, ((y i).val : ℤ) • s.reyeBasis i, funext fun j ↦ ?_⟩
  simp [Finsupp.single_apply]

/-- **The kernel of the reduction is `2R`**: a vector of the Reye lattice reduces to zero exactly
when it is twice a vector of the Reye lattice. -/
theorem toReyeReduction_eq_zero_iff {x : s.reyeLattice} :
    s.toReyeReduction x = 0 ↔ ∃ y : s.reyeLattice, (2 : ℤ) • y = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hdvd (i : Fin 10) : (2 : ℤ) ∣ s.reyeBasis.repr x i := by
      have h : s.toReyeReduction x i = (0 : ReyeReduction) i := congrArg (· i) hx
      rwa [toReyeReduction_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    refine ⟨∑ i, (s.reyeBasis.repr x i / 2) • s.reyeBasis i, ?_⟩
    conv_rhs => rw [← s.reyeBasis.sum_repr x]
    simp only [Finset.smul_sum, smul_smul, Int.mul_ediv_cancel' (hdvd _)]
  · rintro ⟨y, rfl⟩
    funext i
    simp only [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_ofNat, Pi.zero_apply]
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- The intersection form is symmetric on the Reye lattice, since the intersection matrix of the
roots is. -/
private theorem apply_comm (x y : s.reyeLattice) : B y x = B x y := by
  have h : (B.restrict s.reyeLattice).flip = B.restrict s.reyeLattice :=
    LinearMap.BilinForm.ext_basis s.reyeBasis fun i j ↦ by
      simp only [LinearMap.BilinForm.flip_apply, restrict_apply, LinearMap.domRestrict_apply,
        coe_reyeBasis, apply_reyeRoot_reyeRoot]
      revert i j
      decide
  simpa using LinearMap.congr_fun₂ h x y

/-- **The reduction carries the intersection form to the polar form of `reyeQuadratic`**:
the polar form of the reductions of `x` and `y` is `x · y` modulo `2`. -/
theorem polar_reyeQuadratic_toReyeReduction (x y : s.reyeLattice) :
    polar reyeQuadratic (s.toReyeReduction x) (s.toReyeReduction y) = (B x y : ZMod 2) := by
  have h : ((polarBilin reyeQuadratic).restrictScalars₁₂ ℤ ℤ).compl₁₂ s.toReyeReduction
      s.toReyeReduction =
        (B.restrict s.reyeLattice).compr₂ (Int.castAddHom (ZMod 2)).toIntLinearMap :=
    LinearMap.ext_basis s.reyeBasis s.reyeBasis fun i j ↦ by
      simp only [compl₁₂_apply, restrictScalars₁₂_apply_apply, polarBilin_apply_apply,
        toReyeReduction_reyeBasis, polar_reyeQuadratic_single_single, compr₂_apply, restrict_apply,
        domRestrict_apply, coe_reyeBasis, apply_reyeRoot_reyeRoot_eq_neg_integralGramMatrix,
        AddMonoidHom.coe_toIntLinearMap, eq_intCast, Int.cast_neg, Int.coe_castAddHom,
        ZMod.neg_eq_self_mod_two]
  simpa using LinearMap.congr_fun₂ h x y

/-- Half the norm of a vector of the Reye lattice reduces to `reyeQuadratic` of its reduction.
This is checked on the roots, where `β · β = -2` and `q(eᵢ) = 1`, and propagated by bilinearity,
using `polar_reyeQuadratic_toReyeReduction` for the cross terms. -/
private theorem exists_apply_self_eq_two_mul (x : s.reyeLattice) :
    ∃ n : ℤ, B x x = 2 * n ∧ reyeQuadratic (s.toReyeReduction x) = n := by
  have hx : x ∈ span ℤ (Set.range s.reyeBasis) := s.reyeBasis.span_eq ▸ mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨-1, by simp [apply_reyeRoot_reyeRoot], ?_⟩
    rw [toReyeReduction_reyeBasis, reyeQuadratic_single]
    rfl
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨n, hn, hqn⟩ := ihx
    obtain ⟨m, hm, hqm⟩ := ihy
    refine ⟨n + m + B x y, ?_, ?_⟩
    · simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
      linear_combination hn + hm + s.apply_comm x y
    · rw [map_add, QuadraticMap.map_add reyeQuadratic, hqn, hqm,
        s.polar_reyeQuadratic_toReyeReduction]
      push_cast
      ring
  | smul a x _ ih =>
    obtain ⟨n, hn, hqn⟩ := ih
    refine ⟨a * a * n, ?_, ?_⟩
    · simp only [Submodule.coe_smul, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * a * hn
    · rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod 2), QuadraticMap.map_smul, hqn,
        smul_eq_mul]
      push_cast
      ring

/-- The Reye lattice is even: `x · x` is even for every `x ∈ R`. -/
theorem even_apply_self (x : s.reyeLattice) : Even (B x x) := by
  obtain ⟨n, hn, -⟩ := s.exists_apply_self_eq_two_mul x
  exact ⟨n, by omega⟩

/-- **The reduction carries half the norm to `reyeQuadratic`**: if `x · x = 2n` then
`q` takes the value `n` modulo `2` on the reduction of `x`. -/
theorem reyeQuadratic_toReyeReduction {x : s.reyeLattice} {n : ℤ} (h : B x x = 2 * n) :
    reyeQuadratic (s.toReyeReduction x) = n := by
  obtain ⟨m, hm, hqm⟩ := s.exists_apply_self_eq_two_mul x
  rw [hqm, show m = n by omega]

/-! ### The vectors of `2L` inside the Reye lattice -/

/-- The lift `β₀ + β₅ + β₇ + β₉` of the radical vector `u` is twice the vector `f₅ + f₇ + f₉ - δ`
of the lattice of the sequence. -/
private theorem reyeRoot_add_eq_two_smul :
    s.reyeRoot 0 + s.reyeRoot 5 + s.reyeRoot 7 + s.reyeRoot 9 =
      (2 : ℤ) • (s.f 4 + s.f 6 + s.f 8 - s.δ) := by
  have h := s.three_smul_δ
  norm_num [Fin.sum_univ_succ, Fin.succ] at h
  simp only [reyeRoot_zero, reyeRoot_five, reyeRoot_seven, reyeRoot_nine]
  linear_combination (norm := module) h

/-- The lift `β₀ + β₅ + β₇ + β₉` reduces to the radical vector `u = e₀ + e₅ + e₇ + e₉`. -/
private theorem toReyeReduction_reyeRadicalU_lift :
    s.toReyeReduction (s.reyeBasis 0 + s.reyeBasis 5 + s.reyeBasis 7 + s.reyeBasis 9) =
      reyeRadicalU := by
  simp only [map_add, toReyeReduction_reyeBasis]
  decide

/-- **The vectors of `2L` in the Reye lattice**: a vector `z` of the Reye lattice is twice a vector
of the lattice `L` of the sequence exactly when its pairing with every vector of the Reye lattice
is even and its norm `z · z` is divisible by `4`. Modulo `2R` these are the vectors reducing to
`0` or to the radical vector `u` of the polar form, the only radical vectors with `q = 0`. -/
theorem exists_two_smul_eq_iff {z : M} (hz : z ∈ s.reyeLattice) :
    (∃ x ∈ s.lattice, (2 : ℤ) • x = z) ↔
      (∀ y ∈ s.reyeLattice, Even (B z y)) ∧ 4 ∣ B z z := by
  refine ⟨?_, fun ⟨hev, h4⟩ ↦ ?_⟩
  · rintro ⟨x, -, rfl⟩
    refine ⟨fun y _ ↦ ⟨B x y, by simp; ring⟩, ⟨B x x, by simp; ring⟩⟩
  set z' : s.reyeLattice := ⟨z, hz⟩
  -- The reduction of `z` lies in the polar radical `⟨u, z⟩` and is isotropic for `q`.
  have hrad : s.toReyeReduction z' ∈ LinearMap.ker (polarBilin reyeQuadratic) := by
    refine LinearMap.ext fun h ↦ ?_
    obtain ⟨y, rfl⟩ := s.toReyeReduction_surjective h
    rw [polarBilin_apply_apply, s.polar_reyeQuadratic_toReyeReduction, LinearMap.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.mp (hev y y.property)
  obtain ⟨k, hk⟩ := h4
  have hq : reyeQuadratic (s.toReyeReduction z') = 0 := by
    rw [s.reyeQuadratic_toReyeReduction (n := 2 * k) (by simp [z', hk]; ring)]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  rw [ker_polarBilin_reyeQuadratic, Submodule.mem_span_pair] at hrad
  obtain ⟨a, b, hab⟩ := hrad
  have hb : b = 0 := by rw [← hq, ← hab, reyeQuadratic_smul_add_smul]
  -- So `z ≡ a (β₀ + β₅ + β₇ + β₉)` modulo `2R`, and `β₀ + β₅ + β₇ + β₉ ∈ 2L`.
  obtain ⟨w, hw⟩ := (s.toReyeReduction_eq_zero_iff (x := z' -
    ((a.val : ℤ) • (s.reyeBasis 0 + s.reyeBasis 5 + s.reyeBasis 7 + s.reyeBasis 9)))).mp (by
      rw [map_sub, map_zsmul, s.toReyeReduction_reyeRadicalU_lift, ← hab, hb, zero_smul, add_zero,
        ← Int.cast_smul_eq_zsmul (ZMod 2), Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
  refine ⟨(w : M) + (a.val : ℤ) • (s.f 4 + s.f 6 + s.f 8 - s.δ),
    add_mem (s.reyeLattice_le_lattice w.property) (smul_mem _ _ (sub_mem (add_mem (add_mem
      (s.f_mem_lattice 4) (s.f_mem_lattice 6)) (s.f_mem_lattice 8)) s.δ_mem_lattice)), ?_⟩
  have hw' := congrArg Subtype.val hw
  simp only [SetLike.val_smul, Submodule.coe_sub, Submodule.coe_add, coe_reyeBasis, z'] at hw'
  rw [smul_add, hw', smul_comm, ← s.reyeRoot_add_eq_two_smul]
  abel

/-! ### Extension of isometries -/

variable {s}

/-- Doubling, as a linear map from the lattice of the sequence to the Reye lattice. -/
private noncomputable def double : s.lattice →ₗ[ℤ] s.reyeLattice :=
  LinearMap.codRestrict s.reyeLattice ((2 : ℤ) • s.lattice.subtype)
    fun x ↦ s.two_smul_mem_reyeLattice x.property

private theorem coe_double (x : s.lattice) : (double x : M) = (2 : ℤ) • (x : M) := (rfl)

private theorem double_inclusion (x : s.reyeLattice) :
    double (Submodule.inclusion s.reyeLattice_le_lattice x) = (2 : ℤ) • x :=
  Subtype.ext (by simp [coe_double])

/-- An isometry of the Reye lattice maps `2L` into itself: for `x ∈ L` the image of `2x` is again
twice a vector of `L`, because the conditions of `exists_two_smul_eq_iff` are invariant under
isometries. -/
private theorem exists_two_smul_eq_isometry (g : (B.restrict s.reyeLattice).isometryGroup)
    (x : s.lattice) : ∃ y : s.lattice, (2 : ℤ) • (y : M) =
      ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) (double x) : M) := by
  have hg (u v : s.reyeLattice) :
      B ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) u) ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) v) =
        B u v := by
    simpa using LinearMap.isometryGroup_map_app _ g u v
  have hev : ∀ v ∈ s.reyeLattice,
      Even (B ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) (double x)) v) := by
    intro v hv
    obtain ⟨w, hw⟩ := (g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice).surjective ⟨v, hv⟩
    rw [show v = ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) w : M) by rw [hw], hg, coe_double]
    exact ⟨B x w, by simp; ring⟩
  have h4 : 4 ∣ B ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) (double x))
      ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) (double x)) := by
    rw [hg, coe_double]
    exact ⟨B x x, by simp; ring⟩
  obtain ⟨y, hy, hxy⟩ := (s.exists_two_smul_eq_iff (Subtype.property _)).mpr ⟨hev, h4⟩
  exact ⟨⟨y, hy⟩, hxy⟩

/-- The extension of an isometry `g` of the Reye lattice to the lattice of the sequence, as a
function: `x ↦ g(2x) / 2`. -/
private noncomputable def extendFun (g : (B.restrict s.reyeLattice).isometryGroup)
    (x : s.lattice) : s.lattice :=
  (exists_two_smul_eq_isometry g x).choose

private theorem two_smul_extendFun (g : (B.restrict s.reyeLattice).isometryGroup)
    (x : s.lattice) : (2 : ℤ) • (extendFun g x : M) =
      ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) (double x) : M) :=
  (exists_two_smul_eq_isometry g x).choose_spec

/-- The extension of an isometry `g` of the Reye lattice to the lattice of the sequence, as a
linear map. -/
private noncomputable def extendLinearMap (g : (B.restrict s.reyeLattice).isometryGroup) :
    s.lattice →ₗ[ℤ] s.lattice where
  toFun := extendFun g
  map_add' x y := by
    refine smul_right_injective s.lattice (two_ne_zero (α := ℤ)) (Subtype.ext ?_)
    simp only [smul_add, Submodule.coe_add, Submodule.coe_smul, map_add, two_smul_extendFun]
  map_smul' a x := by
    refine smul_right_injective s.lattice (two_ne_zero (α := ℤ)) (Subtype.ext ?_)
    simp only [smul_comm (2 : ℤ) a, Submodule.coe_smul, RingHom.id_apply, map_zsmul,
      two_smul_extendFun]

private theorem two_smul_extendLinearMap (g : (B.restrict s.reyeLattice).isometryGroup)
    (x : s.lattice) : (2 : ℤ) • (extendLinearMap g x : M) =
      ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) (double x) : M) :=
  two_smul_extendFun g x

private theorem extendLinearMap_inclusion (g : (B.restrict s.reyeLattice).isometryGroup)
    (x : s.reyeLattice) :
    extendLinearMap g (Submodule.inclusion s.reyeLattice_le_lattice x) =
      Submodule.inclusion s.reyeLattice_le_lattice
        ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) x) := by
  refine smul_right_injective s.lattice (two_ne_zero (α := ℤ)) (Subtype.ext ?_)
  simp [two_smul_extendLinearMap, double_inclusion]

private theorem extendLinearMap_comp_inv (g : (B.restrict s.reyeLattice).isometryGroup) :
    extendLinearMap g ∘ₗ extendLinearMap g⁻¹ = LinearMap.id :=
  s.ext_reyeLattice <| LinearMap.ext fun x ↦ by
    simp [extendLinearMap_inclusion]

private theorem extendLinearMap_inv_comp (g : (B.restrict s.reyeLattice).isometryGroup) :
    extendLinearMap g⁻¹ ∘ₗ extendLinearMap g = LinearMap.id :=
  s.ext_reyeLattice <| LinearMap.ext fun x ↦ by
    simp [extendLinearMap_inclusion]

private theorem extendLinearMap_mem_isometryGroup
    (g : (B.restrict s.reyeLattice).isometryGroup) :
    LinearEquiv.ofLinearMap (extendLinearMap g) (extendLinearMap g⁻¹) (extendLinearMap_comp_inv g)
      (extendLinearMap_inv_comp g) ∈ (B.restrict s.lattice).isometryGroup := by
  refine LinearMap.mem_isometryGroup_iff.2 fun x y ↦ ?_
  have h := LinearMap.isometryGroup_map_app _ g (double x) (double y)
  simp only [restrict_apply, domRestrict_apply] at h
  rw [← two_smul_extendLinearMap, ← two_smul_extendLinearMap, coe_double, coe_double] at h
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at h
  simp only [restrict_apply, domRestrict_apply, LinearEquiv.coe_ofLinearMap]
  omega

/-- **The extension of isometries of the Reye lattice to the lattice of the sequence.** Every
isometry `g` of `R` extends to an isometry of `L`
(`LinearMap.BilinForm.IsotropicTenSequence.extendIsometry_inclusion`), namely `x ↦ g(2x) / 2`,
and this extension is unique
(`LinearMap.BilinForm.IsotropicTenSequence.eq_extendIsometry_iff`). -/
noncomputable def extendIsometry :
    (B.restrict s.reyeLattice).isometryGroup →* (B.restrict s.lattice).isometryGroup where
  toFun g := ⟨_, extendLinearMap_mem_isometryGroup g⟩
  map_one' := Subtype.ext <| LinearEquiv.toLinearMap_injective <| s.ext_reyeLattice <|
    LinearMap.ext fun x ↦ by simp [extendLinearMap_inclusion]
  map_mul' g h := Subtype.ext <| LinearEquiv.toLinearMap_injective <| s.ext_reyeLattice <|
    LinearMap.ext fun x ↦ by simp [extendLinearMap_inclusion]

/-- **`extendIsometry g` extends `g`**: it agrees with `g` on the Reye lattice. -/
@[simp]
theorem extendIsometry_inclusion (g : (B.restrict s.reyeLattice).isometryGroup)
    (x : s.reyeLattice) :
    (extendIsometry g : s.lattice ≃ₗ[ℤ] s.lattice)
        (Submodule.inclusion s.reyeLattice_le_lattice x) =
      Submodule.inclusion s.reyeLattice_le_lattice
        ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) x) :=
  extendLinearMap_inclusion g x

/-- The extension of `g` sends `x` to half of `g(2x)`: `2 ĝ(x) = g(2x)`. -/
theorem two_smul_extendIsometry_apply (g : (B.restrict s.reyeLattice).isometryGroup)
    (x : s.lattice) :
    (2 : ℤ) • ((extendIsometry g : s.lattice ≃ₗ[ℤ] s.lattice) x : M) =
      ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) ⟨(2 : ℤ) • (x : M),
        s.two_smul_mem_reyeLattice x.property⟩ : M) :=
  two_smul_extendLinearMap g x

/-- **The extension is unique**: an isometry of the lattice of the sequence is the extension of
`g` exactly when it agrees with `g` on the Reye lattice. -/
theorem eq_extendIsometry_iff {g : (B.restrict s.reyeLattice).isometryGroup}
    {h : (B.restrict s.lattice).isometryGroup} :
    h = extendIsometry g ↔ ∀ x : s.reyeLattice,
      (h : s.lattice ≃ₗ[ℤ] s.lattice) (Submodule.inclusion s.reyeLattice_le_lattice x) =
        Submodule.inclusion s.reyeLattice_le_lattice
          ((g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) x) := by
  refine ⟨fun h' x ↦ h' ▸ extendIsometry_inclusion g x, fun H ↦ ?_⟩
  refine Subtype.ext <| LinearEquiv.toLinearMap_injective <| s.ext_reyeLattice <|
    LinearMap.ext fun x ↦ ?_
  simp [H]

/-- The extension of isometries is injective. -/
theorem extendIsometry_injective :
    Function.Injective (extendIsometry : (B.restrict s.reyeLattice).isometryGroup →* _) := by
  intro g h hgh
  refine Subtype.ext <| LinearEquiv.ext fun x ↦ Submodule.inclusion_injective
    s.reyeLattice_le_lattice ?_
  rw [← extendIsometry_inclusion, ← extendIsometry_inclusion, hgh]

/-- An isometry of the lattice of the sequence mapping the Reye lattice into itself, restricted to
the Reye lattice. -/
private noncomputable def restrictLinearMap (h : s.lattice ≃ₗ[ℤ] s.lattice)
    (hR : ∀ x : s.lattice, (x : M) ∈ s.reyeLattice → (h x : M) ∈ s.reyeLattice) :
    s.reyeLattice →ₗ[ℤ] s.reyeLattice :=
  LinearMap.codRestrict s.reyeLattice
    (s.lattice.subtype ∘ₗ h.toLinearMap ∘ₗ Submodule.inclusion s.reyeLattice_le_lattice)
    fun x ↦ hR _ x.property

private theorem inclusion_restrictLinearMap (h : s.lattice ≃ₗ[ℤ] s.lattice)
    (hR : ∀ x : s.lattice, (x : M) ∈ s.reyeLattice → (h x : M) ∈ s.reyeLattice)
    (x : s.reyeLattice) :
    Submodule.inclusion s.reyeLattice_le_lattice (restrictLinearMap h hR x) =
      h (Submodule.inclusion s.reyeLattice_le_lattice x) :=
  (rfl)

/-- **The extensions are exactly the isometries of `L` preserving `R`**: the range of
`extendIsometry` is the stabilizer of the Reye lattice in the isometry group of the lattice of the
sequence. -/
theorem range_extendIsometry :
    (extendIsometry : (B.restrict s.reyeLattice).isometryGroup →* _).range =
      MulAction.stabilizer (B.restrict s.lattice).isometryGroup
        ((↑) ⁻¹' (s.reyeLattice : Set M) : Set s.lattice) := by
  ext h
  rw [MonoidHom.mem_range, MulAction.mem_stabilizer_set]
  simp only [LinearMap.isometryGroup_smul_def, Set.mem_preimage, SetLike.mem_coe]
  constructor
  · rintro ⟨g, rfl⟩ x
    -- `ĝ` and `ĝ⁻¹ = (g⁻¹)^` both map `R` into itself.
    have hmaps (g : (B.restrict s.reyeLattice).isometryGroup) (x : s.lattice)
        (hx : (x : M) ∈ s.reyeLattice) :
        ((extendIsometry g : s.lattice ≃ₗ[ℤ] s.lattice) x : M) ∈ s.reyeLattice := by
      obtain ⟨y, rfl⟩ : ∃ y : s.reyeLattice, Submodule.inclusion s.reyeLattice_le_lattice y = x :=
        ⟨⟨x, hx⟩, rfl⟩
      rw [extendIsometry_inclusion, Submodule.coe_inclusion]
      exact Subtype.property _
    refine ⟨fun hx ↦ ?_, hmaps g x⟩
    have := hmaps g⁻¹ _ hx
    rwa [map_inv, Subgroup.coe_inv, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply] at this
  · intro H
    have Hinv (x : s.lattice) :
        (((h⁻¹ : (B.restrict s.lattice).isometryGroup) : s.lattice ≃ₗ[ℤ] s.lattice) x : M) ∈
          s.reyeLattice ↔ (x : M) ∈ s.reyeLattice := by
      rw [← H, Subgroup.coe_inv, LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply]
    have hinj := Submodule.inclusion_injective s.reyeLattice_le_lattice
    let e : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice := LinearEquiv.ofLinearMap
      (restrictLinearMap h fun x ↦ (H x).2) (restrictLinearMap h⁻¹ fun x ↦ (Hinv x).2)
      (LinearMap.ext fun x ↦ hinj (by
        simp [inclusion_restrictLinearMap, LinearEquiv.coe_inv]))
      (LinearMap.ext fun x ↦ hinj (by
        simp [inclusion_restrictLinearMap, LinearEquiv.coe_inv]))
    have hincl (x : s.reyeLattice) :
        Submodule.inclusion s.reyeLattice_le_lattice (e x) =
          (h : s.lattice ≃ₗ[ℤ] s.lattice) (Submodule.inclusion s.reyeLattice_le_lattice x) :=
      inclusion_restrictLinearMap _ (fun x ↦ (H x).2) x
    have he : e ∈ (B.restrict s.reyeLattice).isometryGroup := by
      refine LinearMap.mem_isometryGroup_iff.2 fun x y ↦ ?_
      have hxy := LinearMap.isometryGroup_map_app _ h
        (Submodule.inclusion s.reyeLattice_le_lattice x)
        (Submodule.inclusion s.reyeLattice_le_lattice y)
      rw [← hincl, ← hincl] at hxy
      simpa using hxy
    exact ⟨⟨e, he⟩, (eq_extendIsometry_iff.2 fun x ↦ (hincl x).symm).symm⟩

/-- **The isometry group of the Reye lattice is the stabilizer of the Reye lattice in the isometry
group of the lattice of the sequence**, by extension of isometries. -/
noncomputable def extendIsometryEquiv :
    (B.restrict s.reyeLattice).isometryGroup ≃*
      MulAction.stabilizer (B.restrict s.lattice).isometryGroup
        ((↑) ⁻¹' (s.reyeLattice : Set M) : Set s.lattice) :=
  (MonoidHom.ofInjective extendIsometry_injective).trans
    (MulEquiv.subgroupCongr range_extendIsometry)

/-- The isomorphism `extendIsometryEquiv` is the extension of isometries. -/
@[simp]
theorem coe_extendIsometryEquiv_apply (g : (B.restrict s.reyeLattice).isometryGroup) :
    (extendIsometryEquiv g : (B.restrict s.lattice).isometryGroup) = extendIsometry g :=
  (rfl)

/-- **On the reflection group the extension is the action of the T246 Coxeter group** on the
lattice of the sequence. -/
theorem extendIsometry_reyeAction (w : reyeDiagram.Group) :
    extendIsometry ⟨s.reyeAction w,
      s.reyeReflectionGroup_le_isometryGroup (s.mem_reyeReflectionGroup_iff.2 ⟨w, rfl⟩)⟩ =
      ⟨s.latticeAction w, s.latticeAction_mem_isometryGroup w⟩ :=
  (eq_extendIsometry_iff.2 fun x ↦ s.latticeAction_inclusion w x).symm

end LinearMap.BilinForm.IsotropicTenSequence
