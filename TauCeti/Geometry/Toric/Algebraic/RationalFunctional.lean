/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Rational functionals of an integral lattice

A rational functional is a rational multiple of the real extension of one
integral character. Finite sums have this form by clearing denominators. The
lattice is the actual scalar-extension datum `TauCeti.Toric.IsIntegralLattice`,
passed as a term rather than a typeclass. These functionals describe rational
normals to affine polyhedra, independently of their real offsets. A functional is
rational exactly when it takes rational values on the lattice. For the standard
lattice `ℤ^ι` in `ℝ^ι`, with `ι` finite, the rational functionals are the dot
products with rational vectors.

Adapted from `Mei/Geometry/Toric/Algebraic/RationalFunctional.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `61509bfe75ce943898bc99cfa509fb40bb78c614` (Apache 2.0).
-/

public section

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

/-- A rational multiple of the real extension of an integral character. -/
def IsRationalFunctional (h : IsIntegralLattice i) (f : Module.Dual ℝ V) : Prop :=
  ∃ (q : ℚ) (m : Module.Dual ℤ N), f = (q : ℝ) • h.realCharacter m.toAddMonoidHom

namespace IsRationalFunctional

variable {h : IsIntegralLattice i} {f g : Module.Dual ℝ V}

/-- The definition is precisely a rational multiple of an integral character. -/
theorem iff_exists_character : IsRationalFunctional h f ↔
    ∃ (q : ℚ) (m : Module.Dual ℤ N), f = (q : ℝ) • h.realCharacter m.toAddMonoidHom :=
  Iff.rfl

/-- The zero functional is rational. -/
@[simp]
theorem zero (h : IsIntegralLattice i) : IsRationalFunctional h 0 :=
  ⟨0, 0, by simp⟩

/-- The real extension of an integral character is rational. -/
theorem realCharacter (h : IsIntegralLattice i) (m : Module.Dual ℤ N) :
    IsRationalFunctional h (h.realCharacter m.toAddMonoidHom) :=
  ⟨1, m, by simp⟩

/-- Addition preserves rational functionals, by a common denominator. -/
theorem add (hf : IsRationalFunctional h f) (hg : IsRationalFunctional h g) :
    IsRationalFunctional h (f + g) := by
  obtain ⟨q, m, rfl⟩ := hf
  obtain ⟨r, n, rfl⟩ := hg
  let a : ℤ := q.num * r.den
  let b : ℤ := r.num * q.den
  refine ⟨(q.den * r.den : ℚ)⁻¹, a • m + b • n, ?_⟩
  have hchar : h.realCharacter (a • m + b • n).toAddMonoidHom =
      (a : ℝ) • h.realCharacter m.toAddMonoidHom +
        (b : ℝ) • h.realCharacter n.toAddMonoidHom := by
    symm
    apply h.eq_realCharacter
    intro n
    simp
  rw [hchar, smul_add, smul_smul, smul_smul]
  have hqden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hrden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hq : (q : ℝ) = q.num / q.den := Rat.cast_def q
  have hr : (r : ℝ) = r.num / r.den := Rat.cast_def r
  congr 1 <;> congr 1 <;> push_cast [a, b] <;>
    simp only [hq, hr] <;> field_simp

/-- Negating a rational functional preserves rationality. -/
theorem neg (hf : IsRationalFunctional h f) : IsRationalFunctional h (-f) := by
  obtain ⟨q, m, rfl⟩ := hf
  refine ⟨-q, m, ?_⟩
  ext x
  simp

/-- Subtracting rational functionals preserves rationality. -/
theorem sub (hf : IsRationalFunctional h f) (hg : IsRationalFunctional h g) :
    IsRationalFunctional h (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Multiplication by a rational scalar preserves rationality. -/
theorem rat_smul (hf : IsRationalFunctional h f) (q : ℚ) :
    IsRationalFunctional h ((q : ℝ) • f) := by
  obtain ⟨r, m, rfl⟩ := hf
  exact ⟨q * r, m, by simp [smul_smul]⟩

/-- Every finite sum of rational functionals is rational. -/
theorem sum {ι : Type*} (s : Finset ι) (f : ι → Module.Dual ℝ V)
    (hf : ∀ j ∈ s, IsRationalFunctional h (f j)) :
    IsRationalFunctional h (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

/-- A rational functional takes rational values on lattice points. -/
theorem exists_rat_apply (hf : IsRationalFunctional h f) (n : N) :
    ∃ q : ℚ, f (i n) = (q : ℝ) := by
  obtain ⟨q, m, rfl⟩ := hf
  exact ⟨q * (m n : ℚ), by simp⟩

/-- A functional is rational exactly when it takes rational values on lattice points. -/
theorem iff_forall_exists_rat_apply :
    IsRationalFunctional h f ↔ ∀ n, ∃ q : ℚ, f (i n) = (q : ℝ) := by
  refine ⟨exists_rat_apply, fun hf => ?_⟩
  have := h.free
  have := h.finite
  let b := Module.Free.chooseBasis ℤ N
  rw [← (h.isBaseChange.basis b).sum_dual_apply_smul_coord f]
  refine sum _ _ fun j _ => ?_
  obtain ⟨q, hq⟩ := hf (b j)
  rw [h.isBaseChange.basis_apply, AddMonoidHom.coe_toIntLinearMap, hq, ← h.realCharacter_coord]
  exact (realCharacter h (b.coord j)).rat_smul q

/-- A rational functional takes rational values at the points that have a positive multiple in the
lattice. -/
theorem exists_rat_apply_of_mem_nsmulSaturation (hf : IsRationalFunctional h f) {x : V}
    (hx : x ∈ (AddMonoidHom.mrange i).nsmulSaturation) : ∃ q : ℚ, f x = (q : ℝ) := by
  obtain ⟨n, hn, v, hv⟩ := AddSubmonoid.mem_nsmulSaturation.1 hx
  obtain ⟨q, hq⟩ := hf.exists_rat_apply v
  refine ⟨q / n, ?_⟩
  rw [hv, map_nsmul, nsmul_eq_mul] at hq
  push_cast
  rw [← hq, mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]

/-- A rational functional has the same kernel as an integral character's real
extension. The zero functional is allowed, using the zero character. -/
theorem exists_ker_eq_ker_realCharacter (hf : IsRationalFunctional h f) :
    ∃ m : N →+ ℤ, f.ker = (h.realCharacter m).ker := by
  obtain ⟨q, m, rfl⟩ := hf
  by_cases hq : q = 0
  · refine ⟨0, ?_⟩
    simp [hq]
  · exact ⟨m.toAddMonoidHom, LinearMap.ker_smul _ (q : ℝ) (by exact_mod_cast hq)⟩

section Maps

variable {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
  {i' : N' →+ V'} {h' : IsIntegralLattice i'} {f' : Module.Dual ℝ V'}

/-- Pullback by a real-linear map compatible with an integral lattice map
preserves rational functionals. -/
theorem comp (hf : IsRationalFunctional h' f') (h : IsIntegralLattice i)
    (u : N →+ N') (T : V →ₗ[ℝ] V') (hT : ∀ n, T (i n) = i' (u n)) :
    IsRationalFunctional h (f'.comp T) := by
  obtain ⟨q, m, rfl⟩ := hf
  refine ⟨q, m.comp u.toIntLinearMap, ?_⟩
  rw [LinearMap.smul_comp, ← h.realCharacter_comp h' u T hT]
  rfl

/-- The canonical real extension of an integral map preserves rationality
under pullback. -/
theorem comp_extend (hf : IsRationalFunctional h' f') (h : IsIntegralLattice i)
    (u : N →+ N') : IsRationalFunctional h (f'.comp (h.extend i' u)) :=
  hf.comp h u (h.extend i' u) (fun n => h.extend_apply i' u n)

end Maps

end IsRationalFunctional

/-- A vector is a rational point for `ℤ^ι` exactly when its coordinates are rational. -/
theorem mem_nsmulSaturation_mrange_intCast_compLeft_iff {ι : Type*} [Finite ι] {x : ι → ℝ} :
    x ∈ (AddMonoidHom.mrange ((Int.castAddHom ℝ).compLeft ι)).nsmulSaturation ↔
      ∃ q : ι → ℚ, (fun j => (q j : ℝ)) = x := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro hx
    obtain ⟨n, hn, z, hz⟩ := AddSubmonoid.mem_nsmulSaturation.1 hx
    refine ⟨fun j => z j / n, funext fun j => ?_⟩
    have hj : (z j : ℝ) = n * x j := by simpa using congrFun hz j
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [hj, hn']
  · rintro ⟨q, rfl⟩
    rw [← Finset.univ_sum_single fun j => (q j : ℝ)]
    refine sum_mem fun j _ => AddSubmonoid.mem_nsmulSaturation.2
      ⟨(q j).den, (q j).den_pos, Pi.single j (q j).num, ?_⟩
    have hq : ((q j).den : ℝ) * q j = (q j).num := by exact_mod_cast (q j).den_mul_eq_num
    ext k
    obtain rfl | hk := eq_or_ne k j
    · simp [hq]
    · simp [hk]

/-- The rational functionals for `ℤ^ι` are the dot products with rational vectors. -/
theorem isRationalFunctional_intCast_compLeft_iff {ι : Type*} [Fintype ι]
    {f : Module.Dual ℝ (ι → ℝ)} :
    IsRationalFunctional (isIntegralLattice_intCast_compLeft ι) f ↔
      ∃ δ : ι → ℚ, ∀ x, f x = (fun j => (δ j : ℝ)) ⬝ᵥ x := by
  classical
  constructor
  · intro hf
    choose δ hδ using fun j => hf.exists_rat_apply (Pi.single j 1)
    have hsingle (j : ι) :
        (Int.castAddHom ℝ).compLeft ι (Pi.single j 1) = Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply, apply_ite]
    have hf' : f = ∑ j, (δ j : ℝ) • LinearMap.proj j :=
      LinearMap.pi_ext' fun j => LinearMap.ext_ring <| by
        simpa [hsingle, Pi.single_apply] using hδ j
    exact ⟨δ, fun x => by simp [hf', dotProduct]⟩
  · rintro ⟨δ, hδ⟩
    exact IsRationalFunctional.iff_forall_exists_rat_apply.2 fun n =>
      ⟨∑ j, δ j * n j, by simp [hδ, dotProduct]⟩

/-- A real-linear map is rational when it pulls rational functionals back to
rational functionals. -/
def IsRationalLinearMap {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (h : IsIntegralLattice i) (h' : IsIntegralLattice i')
    (T : V →ₗ[ℝ] V') : Prop :=
  ∀ f : Module.Dual ℝ V', IsRationalFunctional h' f → IsRationalFunctional h (f.comp T)

/-- Rationality of a linear map is precisely preservation of rational functionals
under pullback. -/
theorem isRationalLinearMap_iff {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V']
    [Module ℝ V'] {i' : N' →+ V'} (h : IsIntegralLattice i) (h' : IsIntegralLattice i')
    (T : V →ₗ[ℝ] V') :
    IsRationalLinearMap h h' T ↔
      ∀ f : Module.Dual ℝ V', IsRationalFunctional h' f → IsRationalFunctional h (f.comp T) :=
  Iff.rfl

/-- Scaling a target lattice vector by a rational functional gives a rational linear map. -/
theorem IsRationalFunctional.isRationalLinearMap_smulRight {N' V' : Type*} [AddCommGroup N']
    [AddCommGroup V'] [Module ℝ V'] {i' : N' →+ V'} {h : IsIntegralLattice i}
    {f : Module.Dual ℝ V} (hf : IsRationalFunctional h f) (h' : IsIntegralLattice i') (n' : N') :
    IsRationalLinearMap h h' (f.smulRight (i' n')) := by
  intro f' hf'
  obtain ⟨r, hr⟩ := hf'.exists_rat_apply n'
  convert hf.rat_smul r using 1
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smulRight_apply, smul_eq_mul,
    LinearMap.smul_apply, map_smul, hr, mul_comm]
namespace IsRationalLinearMap

variable {N' N'' V' V'' : Type*} [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V'] [AddCommGroup V''] [Module ℝ V'] [Module ℝ V'']
  {i' : N' →+ V'} {i'' : N'' →+ V''}
  {h : IsIntegralLattice i} {h' : IsIntegralLattice i'} {h'' : IsIntegralLattice i''}

/-- A rational linear map pulls each rational functional back to a rational functional. -/
theorem map_functional {T : V →ₗ[ℝ] V'} (hT : IsRationalLinearMap h h' T)
    {f : Module.Dual ℝ V'} (hf : IsRationalFunctional h' f) :
    IsRationalFunctional h (f.comp T) :=
  hT f hf

/-- The zero real-linear map is rational. -/
@[simp]
theorem zero (h : IsIntegralLattice i) (h' : IsIntegralLattice i') :
    IsRationalLinearMap h h' (0 : V →ₗ[ℝ] V') := by
  intro f _hf
  simp [IsRationalFunctional.zero h]

/-- Addition preserves rational linear maps. -/
theorem add {S T : V →ₗ[ℝ] V'} (hS : IsRationalLinearMap h h' S)
    (hT : IsRationalLinearMap h h' T) : IsRationalLinearMap h h' (S + T) := by
  intro f hf
  simpa [LinearMap.comp_add] using (hS.map_functional hf).add (hT.map_functional hf)

/-- Negation preserves rational linear maps. -/
theorem neg {T : V →ₗ[ℝ] V'} (hT : IsRationalLinearMap h h' T) :
    IsRationalLinearMap h h' (-T) := by
  intro f hf
  simpa [LinearMap.comp_neg] using (hT.map_functional hf).neg

/-- Every finite sum of rational linear maps is rational. -/
theorem sum {ι : Type*} (s : Finset ι) (T : ι → (V →ₗ[ℝ] V'))
    (hT : ∀ j ∈ s, IsRationalLinearMap h h' (T j)) :
    IsRationalLinearMap h h' (∑ j ∈ s, T j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsRationalLinearMap.zero h h'
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact (hT j (Finset.mem_insert_self _ _)).add
      (ih (fun k hk => hT k (Finset.mem_insert_of_mem hk)))

/-- Differences of rational linear maps are rational. -/
theorem sub {S T : V →ₗ[ℝ] V'} (hS : IsRationalLinearMap h h' S)
    (hT : IsRationalLinearMap h h' T) : IsRationalLinearMap h h' (S - T) :=
  (isRationalLinearMap_iff h h' _).mpr fun f hf => by
    simpa [LinearMap.comp_sub] using (hS.map_functional hf).sub (hT.map_functional hf)

/-- Multiplication by a rational scalar preserves rational linear maps. -/
theorem rat_smul {T : V →ₗ[ℝ] V'} (hT : IsRationalLinearMap h h' T) (q : ℚ) :
    IsRationalLinearMap h h' ((q : ℝ) • T) := by
  intro f hf
  simpa [LinearMap.comp_smul] using (hT.map_functional hf).rat_smul q

/-- The identity real-linear map is rational. -/
theorem id (h : IsIntegralLattice i) : IsRationalLinearMap h h LinearMap.id := by
  intro f hf
  simpa using hf

/-- Composites of rational real-linear maps are rational. -/
theorem comp {T : V →ₗ[ℝ] V'} {T' : V' →ₗ[ℝ] V''}
    (hT' : IsRationalLinearMap h' h'' T') (hT : IsRationalLinearMap h h' T) :
    IsRationalLinearMap h h'' (T'.comp T) := by
  intro f hf
  exact hT (f.comp T') (hT' f hf)

/-- Integral compatibility implies rationality. -/
theorem of_integral_compatible (h : IsIntegralLattice i) (h' : IsIntegralLattice i')
    (u : N →+ N') (T : V →ₗ[ℝ] V') (hT : ∀ n, T (i n) = i' (u n)) :
    IsRationalLinearMap h h' T :=
  fun _ hf => hf.comp h u T hT

/-- Every canonically extended integral map is rational. -/
theorem extend (h : IsIntegralLattice i) (h' : IsIntegralLattice i') (u : N →+ N') :
    IsRationalLinearMap h h' (h.extend i' u) :=
  of_integral_compatible h h' u (h.extend i' u) (fun n => h.extend_apply i' u n)

/-- The first projection from a product lattice is rational. -/
theorem fst (h : IsIntegralLattice i) (h' : IsIntegralLattice i') :
    IsRationalLinearMap (h.prod h') h (LinearMap.fst ℝ V V') :=
  of_integral_compatible _ _ (AddMonoidHom.fst N N') _ (fun _ => rfl)

/-- The second projection from a product lattice is rational. -/
theorem snd (h : IsIntegralLattice i) (h' : IsIntegralLattice i') :
    IsRationalLinearMap (h.prod h') h' (LinearMap.snd ℝ V V') :=
  of_integral_compatible _ _ (AddMonoidHom.snd N N') _ (fun _ => rfl)

end IsRationalLinearMap

end TauCeti.Toric
