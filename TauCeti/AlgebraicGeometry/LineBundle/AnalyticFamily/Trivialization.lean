/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Group.AutomorphyFactor.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.AlgebraicGeometry.LineBundle.CoordinateValue
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Cousin.WholeSpace

/-!
# Holomorphic trivializations of a line bundle along a family of complex points

Let `φ : V → X(ℂ)` be a family of complex points of a scheme `X`, parametrised by a complex normed
space `V`, and let `M` be a module sheaf on `X`. A *holomorphic trivialization of `M` along `φ`*
(`TauCeti.SchemePointTopology.AnalyticTrivialization`) assigns to every section `s` of `M` over an
open `U` a function `V → ℂ`, additive in `s`, multiplied by the values of `r` along `φ` when `s` is
multiplied by a regular function `r`, compatible with restriction and holomorphic at every `z` with
`φ z ∈ U`, such that at every `z` some section has a nonzero value. For a line bundle `M` this is a
trivialization of the pull-back of `M` to `V`, described through the values of sections, without an
analytic space attached to `X`.

If `φ` is holomorphic everywhere, `V` is finite-dimensional and `M` is a line bundle, then a
holomorphic trivialization exists
(`TauCeti.SchemePointTopology.nonempty_analyticTrivialization`), since the multiplicative Cousin
problem is solvable on `V`; and any two differ by an entire function without zeros
(`TauCeti.SchemePointTopology.AnalyticTrivialization.exists_differentiable_value_eq_mul`). More
generally, a trivialization can be compared with functions given only on a family of sections, for
instance with theta functions: if at each `z` the values of the sections `q i`, not all zero, are
one multiple `c` of the numbers `w i z` for holomorphic functions `w i`, then `c` is an entire
function of `z` without zeros.

If `φ` is moreover periodic under a subgroup `L` of `V`, as for the uniformisation `V → A(ℂ)` of a
complex abelian variety with period lattice `L`, then translating a trivialization by `l ∈ L` gives
another one, and the quotient is a holomorphic **factor of automorphy**
`value s (z + l) = J l z * value s z`
(`TauCeti.SchemePointTopology.AnalyticTrivialization.exists_automorphyFactor`).

## Main definitions

* `TauCeti.SchemePointTopology.AnalyticTrivialization`: a holomorphic trivialization of a module
  sheaf along a family of complex points.
* `TauCeti.SchemePointTopology.AnalyticTrivialization.translate`,
  `TauCeti.SchemePointTopology.AnalyticTrivialization.ofIso`: its translate by a period of the
  family, and its transport along an isomorphism of module sheaves.
* `TauCeti.SchemePointTopology.AnalyticTrivialization.unit`: the trivialization of the structure
  sheaf by the values of regular functions.

## Main results

* `TauCeti.SchemePointTopology.nonempty_analyticTrivialization`: a line bundle has a holomorphic
  trivialization along a holomorphic family parametrised by a finite-dimensional space.
* `TauCeti.SchemePointTopology.AnalyticTrivialization.exists_differentiable_value_eq_mul`: two
  trivializations differ by an entire function without zeros.
* `TauCeti.SchemePointTopology.AnalyticTrivialization.exists_differentiable_value_eq_mul_of_family`,
  `TauCeti.SchemePointTopology.AnalyticTrivialization.eq_changeFrame_of_family`: the comparison of a
  trivialization, and of its factor of automorphy, with a family of functions.
* `TauCeti.SchemePointTopology.AnalyticTrivialization.exists_automorphyFactor`: along a periodic
  family a trivialization has a holomorphic factor of automorphy.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open AlgebraicGeometry CategoryTheory Filter IsLocalRing Multiplicative Topology
open TauCeti.AutomorphicBundles

namespace TauCeti.SchemePointTopology

variable {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **A holomorphic trivialization of a module sheaf `M` along a family `φ` of complex points**: a
value in `ℂ` at every parameter `z` of every section of `M`, additive and semilinear in the section,
compatible with restriction, holomorphic where the family is in the domain of the section, and such
that at every `z` some section defined at `φ z` has a nonzero value. -/
structure AnalyticTrivialization (M : X.Modules) (φ : V → Points (R := ℂ) f) where
  /-- The value of a section along the family. -/
  value {U : X.Opens} (s : Γ(M, U)) (z : V) : ℂ
  value_add {U : X.Opens} (s t : Γ(M, U)) (z : V) : value (s + t) z = value s z + value t z
  value_smul {U : X.Opens} (r : Γ(X, U)) (s : Γ(M, U)) (z : V) :
    value (r • s) z = (φ z).val.sectionValue r * value s z
  value_res {U W : X.Opens} (i : W ⟶ U) (s : Γ(M, U)) {z : V}
    (hz : (φ z).val (closedPoint ℂ) ∈ W) : value (M.presheaf.map i.op s) z = value s z
  analyticAt_value {U : X.Opens} (s : Γ(M, U)) {z : V} (hz : (φ z).val (closedPoint ℂ) ∈ U) :
    AnalyticAt ℂ (value s) z
  exists_value_ne_zero (z : V) :
    ∃ U : X.Opens, (φ z).val (closedPoint ℂ) ∈ U ∧ ∃ s : Γ(M, U), value s z ≠ 0

namespace AnalyticTrivialization

variable {M N : X.Modules} {φ : V → Points (R := ℂ) f}

attribute [simp] value_add value_smul

/-- The value of the zero section is `0`. -/
@[simp]
theorem value_zero (T : AnalyticTrivialization M φ) {U : X.Opens} (z : V) :
    T.value (0 : Γ(M, U)) z = 0 := by
  simpa using T.value_add (0 : Γ(M, U)) 0 z

/-- The value of the negative of a section is the negative of its value. -/
@[simp]
theorem value_neg (T : AnalyticTrivialization M φ) {U : X.Opens} (s : Γ(M, U)) (z : V) :
    T.value (-s) z = -T.value s z :=
  eq_neg_of_add_eq_zero_left (by rw [← T.value_add, neg_add_cancel, T.value_zero])

/-- The value of a difference of sections is the difference of the values. -/
@[simp]
theorem value_sub (T : AnalyticTrivialization M φ) {U : X.Opens} (s t : Γ(M, U)) (z : V) :
    T.value (s - t) z = T.value s z - T.value t z := by
  rw [sub_eq_add_neg, T.value_add, T.value_neg, sub_eq_add_neg]

/-- Two holomorphic trivializations with the same values of all sections are equal. -/
@[ext]
theorem ext {T T' : AnalyticTrivialization M φ}
    (h : ∀ (U : X.Opens) (s : Γ(M, U)) (z : V), T.value s z = T'.value s z) : T = T' := by
  cases T
  cases T'
  congr
  funext U s z
  exact h U s z

/-- The value of a section is `0` where the family is not in its domain. -/
theorem value_of_notMem (T : AnalyticTrivialization M φ) {U : X.Opens} (s : Γ(M, U)) {z : V}
    (hz : (φ z).val (closedPoint ℂ) ∉ U) : T.value s z = 0 := by
  rw [← one_smul Γ(X, U) s, T.value_smul,
    Scheme.Hom.sectionValue_of_apply_closedPoint_notMem _ hz, zero_mul]

/-- If a section `s` is the multiple `r • σ` of a section `σ` over an open containing `φ z`, then
its value at `z` is the value of `r` times the value of `σ`. -/
theorem value_eq_sectionValue_mul (T : AnalyticTrivialization M φ) {U O W : X.Opens} {s : Γ(M, U)}
    {σ : Γ(M, O)} {r : Γ(X, W)} (i : W ⟶ U) (j : W ⟶ O)
    (hr : r • M.presheaf.map j.op σ = M.presheaf.map i.op s) {z : V}
    (hz : (φ z).val (closedPoint ℂ) ∈ W) :
    T.value s z = (φ z).val.sectionValue r * T.value σ z := by
  rw [← T.value_res i s hz, ← hr, T.value_smul, T.value_res j σ hz]

/-- The translate of a holomorphic trivialization along `φ` by a period of `φ`. -/
def translate (T : AnalyticTrivialization M φ) (a : V) (ha : ∀ z, φ (z + a) = φ z) :
    AnalyticTrivialization M φ where
  value s z := T.value s (z + a)
  value_add s t z := T.value_add s t _
  value_smul r s z := by rw [T.value_smul, ha]
  value_res i s z hz := T.value_res i s (by rwa [ha])
  analyticAt_value s z hz :=
    (T.analyticAt_value s (z := z + a) (by rwa [ha])).comp
      (f := fun z ↦ z + a) (analyticAt_id.add analyticAt_const)
  exists_value_ne_zero z := by simpa only [ha] using T.exists_value_ne_zero (z + a)

/-- The values of the translate of a trivialization. -/
@[simp]
theorem translate_value (T : AnalyticTrivialization M φ) (a : V) (ha : ∀ z, φ (z + a) = φ z)
    {U : X.Opens} (s : Γ(M, U)) (z : V) : (T.translate a ha).value s z = T.value s (z + a) := (rfl)

/-- The transport of a holomorphic trivialization along an isomorphism of module sheaves. -/
noncomputable def ofIso (T : AnalyticTrivialization M φ) (e : M ≅ N) :
    AnalyticTrivialization N φ where
  value {U} s z := T.value (e.inv.app U s) z
  value_add s t z := by rw [map_add, T.value_add]
  value_smul r s z := by rw [Scheme.Modules.Hom.app_smul, T.value_smul]
  value_res i s z hz := by
    rw [← T.value_res i _ hz]
    exact congrArg (T.value · z) (e.inv.mapPresheaf.naturality_apply i.op s)
  analyticAt_value s z hz := T.analyticAt_value _ hz
  exists_value_ne_zero z := by
    obtain ⟨U, hU, s, hs⟩ := T.exists_value_ne_zero z
    refine ⟨U, hU, e.hom.app U s, ?_⟩
    rwa [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
      Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]

/-- The values of the transport of a trivialization along an isomorphism. -/
@[simp]
theorem ofIso_value (T : AnalyticTrivialization M φ) (e : M ≅ N) {U : X.Opens} (s : Γ(N, U))
    (z : V) : (T.ofIso e).value s z = T.value (e.inv.app U s) z := (rfl)

/-- The trivialization of the structure sheaf along a holomorphic family: the value of a section, a
regular function, is its value as a function. -/
noncomputable def unit (hφ : ∀ z, IsAnalyticFamilyAt φ z) :
    AnalyticTrivialization (SheafOfModules.unit X.ringCatSheaf) φ where
  -- Sections of `SheafOfModules.unit X.ringCatSheaf` over `U` are by definition regular functions.
  value {U} s z := (φ z).val.sectionValue (X := X) (U := U) s
  value_add _ _ _ := Scheme.Hom.sectionValue_add _ _ _
  value_smul _ _ _ := Scheme.Hom.sectionValue_mul _ _ _
  value_res i _ _ hz :=
    Scheme.Hom.sectionValue_res _ i (Scheme.preimage_eq_top_of_closedPoint_mem _ hz) _
  analyticAt_value {U} _ {z} hz := isAnalyticFamilyAt_iff.1 (hφ z) U hz _
  exists_value_ne_zero z := ⟨⊤, trivial, (1 : Γ(X, ⊤)), by
    rw [Scheme.Hom.sectionValue_one _ rfl]
    exact one_ne_zero⟩

/-- The values of the trivialization of the structure sheaf are the values of regular functions. -/
theorem unit_value (hφ : ∀ z, IsAnalyticFamilyAt φ z) {U : X.Opens} (r : Γ(X, U)) (z : V) :
    (unit hφ).value (M := SheafOfModules.unit X.ringCatSheaf) (U := U) r z =
      (φ z).val.sectionValue r := (rfl)

/-- In a rank-one trivialization `t` of `M` over an open `O`, the value of a section at a
parameter `z` with `φ z ∈ O` is its coordinate times the value of the basis section. -/
private theorem value_eq_coordinateValue_mul (T : AnalyticTrivialization M φ) {O U : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over O) PUnit ≅ M.over O) {z : V}
    (hz : (φ z).val (closedPoint ℂ) ∈ O) (s : Γ(M, U)) :
    T.value s z = (φ z).val.coordinateValue M t s *
      T.value (Scheme.Modules.trivializationGenerator M t) z := by
  by_cases hU : (φ z).val (closedPoint ℂ) ∈ U
  · have hW : (φ z).val (closedPoint ℂ) ∈ U ⊓ O := ⟨hU, hz⟩
    let i : U ⊓ O ⟶ U := homOfLE inf_le_left
    let j : U ⊓ O ⟶ O := homOfLE inf_le_right
    rw [← T.value_res i s hW,
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M t j
        (M.presheaf.map i.op s), T.value_smul, T.value_res j _ hW,
      Scheme.Hom.coordinateValue_eq_sectionValue _ M t i j
        (Scheme.preimage_eq_top_of_closedPoint_mem _ hW)]
  · rw [T.value_of_notMem s hU, Scheme.Hom.coordinateValue_of_preimage_ne_top _ M t
      (mt closed_point_mem_iff.2 hU), zero_mul]

/-- At a parameter `z` the basis section of a trivialization of the module sheaf near `φ z` has a
nonzero value. -/
private theorem value_trivializationGenerator_ne_zero (T : AnalyticTrivialization M φ)
    {O : X.Opens} (t : SheafOfModules.free (R := X.ringCatSheaf.over O) PUnit ≅ M.over O) {z : V}
    (hz : (φ z).val (closedPoint ℂ) ∈ O) :
    T.value (Scheme.Modules.trivializationGenerator M t) z ≠ 0 := by
  obtain ⟨U, -, s, hs⟩ := T.exists_value_ne_zero z
  rw [T.value_eq_coordinateValue_mul t hz] at hs
  exact right_ne_zero_of_mul hs

/-- At every parameter some member of the family of all sections has a nonzero value. -/
theorem exists_sigma_value_ne_zero (T : AnalyticTrivialization M φ) (z : V) :
    ∃ p : Σ U : X.Opens, Γ(M, U), T.value p.2 z ≠ 0 := by
  obtain ⟨U, -, s, hs⟩ := T.exists_value_ne_zero z
  exact ⟨⟨U, s⟩, hs⟩

/-- **Comparison of a holomorphic trivialization with a family of functions.** Let `q i` be sections
over opens `U i`, whose values do not all vanish at any parameter `z`, and let `w i` be functions on
`V`, holomorphic at the parameters `z` with `φ z ∈ U i`. If at every `z` the values of the sections
`q i` with `φ z ∈ U i` are one multiple of the numbers `w i z`, then they differ by an entire
function without zeros. -/
theorem exists_differentiable_value_eq_mul_of_family (T : AnalyticTrivialization M φ)
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) {ι : Type*} {U : ι → X.Opens} (q : ∀ i, Γ(M, U i))
    {w : ι → V → ℂ}
    (hw : ∀ i z, (φ z).val (closedPoint ℂ) ∈ U i → AnalyticAt ℂ (w i) z)
    (hq : ∀ z, ∃ i, T.value (q i) z ≠ 0)
    (hc : ∀ z, ∃ c : ℂ, ∀ i, (φ z).val (closedPoint ℂ) ∈ U i → T.value (q i) z = c * w i z) :
    ∃ u : V → ℂˣ, (Differentiable ℂ fun z ↦ (u z : ℂ)) ∧
      ∀ i z, (φ z).val (closedPoint ℂ) ∈ U i → T.value (q i) z = u z * w i z := by
  choose c hc using hc
  choose i hi using hq
  have hU (z : V) : (φ z).val (closedPoint ℂ) ∈ U (i z) :=
    not_imp_comm.1 (T.value_of_notMem (q (i z))) (hi z)
  have hcw (z : V) : c z * w (i z) z ≠ 0 := hc z (i z) (hU z) ▸ hi z
  refine ⟨fun z ↦ Units.mk0 (c z) (left_ne_zero_of_mul (hcw z)), fun z ↦ ?_, fun i z hz ↦ by
    simpa only [Units.val_mk0] using hc z i hz⟩
  -- Near `z`, the function `c` is the quotient of the value of some `q i` by `w i`.
  have hwz : w (i z) z ≠ 0 := right_ne_zero_of_mul (hcw z)
  refine (((T.analyticAt_value (q (i z)) (hU z)).div (hw (i z) z (hU z)) hwz).congr
    ?_).differentiableAt
  filter_upwards [(hφ z).eventually_mem (hU z),
    (hw (i z) z (hU z)).continuousAt.eventually_ne hwz] with y hy hy'
  rw [Pi.div_apply, hc y (i z) hy, mul_div_cancel_right₀ _ hy', Units.val_mk0]

/-- **Comparison of factors of automorphy on a family of sections.** Let `q i` be sections over
opens `U i`, whose values do not all vanish at any parameter `z`, and suppose that they are the
multiples `u z * w i z` of functions `w i`. If the values of the `q i` transform under translation
by `L` with the factor `J`, and the `w i` with the factor `K`, then `J` is the change of frame of
`K` by `u`. -/
theorem eq_changeFrame_of_family (T : AnalyticTrivialization M φ) {L : Submodule ℤ V}
    {ι : Type*} {U : ι → X.Opens} (q : ∀ i, Γ(M, U i)) {w : ι → V → ℂ}
    (hq : ∀ z, ∃ i, T.value (q i) z ≠ 0) {u : V → ℂˣ}
    (hu : ∀ i z, (φ z).val (closedPoint ℂ) ∈ U i → T.value (q i) z = u z * w i z)
    {J K : AutomorphyFactor (Multiplicative L) V ℂˣ}
    (hJ : ∀ (l : L) i z, T.value (q i) (z + l) = J (ofAdd l) z * T.value (q i) z)
    (hK : ∀ (l : L) i z, (φ z).val (closedPoint ℂ) ∈ U i →
      w i (z + l) = K (ofAdd l) z * w i z) :
    J = K.changeFrame u := by
  ext g z
  obtain ⟨l, rfl⟩ := ofAdd.surjective g
  obtain ⟨i, hi⟩ := hq z
  have hU {y : V} (hy : T.value (q i) y ≠ 0) : (φ y).val (closedPoint ℂ) ∈ U i :=
    not_imp_comm.1 (T.value_of_notMem (q i)) hy
  have hi' : T.value (q i) (z + l) ≠ 0 := by
    rw [hJ]
    exact mul_ne_zero (Units.ne_zero _) hi
  refine mul_right_cancel₀ hi ?_
  rw [← hJ, hu i _ (hU hi'), hu i z (hU hi), hK l i z (hU hi),
    AutomorphyFactor.changeFrame_apply_ofAdd]
  simp only [Units.val_mul]
  linear_combination -((u (z + l) : ℂ) * K (ofAdd l) z * w i z) * (u z).inv_mul

section Line

variable [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- **Two holomorphic trivializations of a line bundle differ by an entire function without
zeros.** -/
theorem exists_differentiable_value_eq_mul (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (T T' : AnalyticTrivialization M φ) :
    ∃ u : V → ℂˣ, (Differentiable ℂ fun z ↦ (u z : ℂ)) ∧
      ∀ {U : X.Opens} (s : Γ(M, U)) (z : V), T'.value s z = u z * T.value s z := by
  obtain ⟨u, hu, huT⟩ := T'.exists_differentiable_value_eq_mul_of_family hφ
    (fun p : Σ U : X.Opens, Γ(M, U) ↦ p.2) (w := fun p ↦ T.value p.2)
    (fun p z hz ↦ T.analyticAt_value p.2 hz) T'.exists_sigma_value_ne_zero fun z ↦ by
      obtain ⟨O, t, hO⟩ := Scheme.Modules.exists_mem_trivialization M ((φ z).val (closedPoint ℂ))
      have h₀ := T.value_trivializationGenerator_ne_zero t hO
      refine ⟨T'.value (Scheme.Modules.trivializationGenerator M t) z /
        T.value (Scheme.Modules.trivializationGenerator M t) z, fun p _ ↦ ?_⟩
      rw [T'.value_eq_coordinateValue_mul t hO p.2, T.value_eq_coordinateValue_mul t hO p.2]
      field_simp
  refine ⟨u, hu, fun {U} s z ↦ ?_⟩
  by_cases hz : (φ z).val (closedPoint ℂ) ∈ U
  · exact huT ⟨U, s⟩ z hz
  · rw [T'.value_of_notMem s hz, T.value_of_notMem s hz, mul_zero]

/-- **The factor of automorphy of a line bundle along a periodic family.** Let `φ` be a holomorphic
family of complex points, periodic under a subgroup `L` of `V`. For every holomorphic
trivialization of a line bundle along `φ` there is a factor of automorphy `J` for the translations
by `L`, holomorphic on `V`, with `value s (z + l) = J l z * value s z` for every section `s`. -/
theorem exists_automorphyFactor (hφ : ∀ z, IsAnalyticFamilyAt φ z) {L : Submodule ℤ V}
    (hper : ∀ l ∈ L, ∀ z, φ (z + l) = φ z) (T : AnalyticTrivialization M φ) :
    ∃ J : AutomorphyFactor (Multiplicative L) V ℂˣ, (∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ)) ∧
      ∀ (l : L) {U : X.Opens} (s : Γ(M, U)) (z : V),
        T.value s (z + l) = J (ofAdd l) z * T.value s z := by
  choose u hud hu using fun l : L ↦
    exists_differentiable_value_eq_mul hφ T (T.translate l (hper l l.property))
  simp only [translate_value] at hu
  -- The quotients satisfy the cocycle relation because some section has a nonzero value.
  have hadd (l m : L) (z : V) : u (l + m) z = u l (z + m) * u m z := by
    obtain ⟨U, -, s, hs⟩ := T.exists_value_ne_zero z
    refine Units.ext (mul_right_cancel₀ hs ?_)
    rw [← hu, Units.val_mul, mul_assoc, ← hu, ← hu, Submodule.coe_add, add_assoc,
      add_comm (m : V) (l : V)]
  refine ⟨⟨fun g z ↦ u (toAdd g) z, fun z ↦ ?_, fun g h z ↦ ?_⟩, fun g ↦ hud _,
    fun l U s z ↦ hu l s z⟩
  · simpa using hadd 0 0 z
  · rw [toAdd_mul, hadd, Submodule.multiplicative_smul_eq_add, add_comm z]

end Line

end AnalyticTrivialization

/-- **A line bundle is holomorphically trivial along a family parametrised by a vector space.** For
a finite-dimensional complex normed space `V` and a family `φ : V → X(ℂ)` holomorphic everywhere,
every line bundle on `X` has a holomorphic trivialization along `φ`. -/
theorem nonempty_analyticTrivialization [FiniteDimensional ℂ V] (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {φ : V → Points (R := ℂ) f}
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) : Nonempty (AnalyticTrivialization M φ) := by
  -- Trivializations `t p` of the line bundle near `φ p`, and the cover of `V` by their preimages.
  choose O t ht using fun p ↦ Scheme.Modules.exists_mem_trivialization M ((φ p).val (closedPoint ℂ))
  let σ (p : V) := Scheme.Modules.trivializationGenerator M (t p)
  let S (p : V) : Set V := {z | (φ z).val (closedPoint ℂ) ∈ O p}
  have htop {U : X.Opens} {z : V} (hz : (φ z).val (closedPoint ℂ) ∈ U) :
      (φ z).val ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem _ hz
  have hS (p : V) : IsOpen (S p) :=
    isOpen_iff_mem_nhds.2 fun z hz ↦ (hφ z).eventually_mem hz
  have han {U : X.Opens} (p : V) (s : Γ(M, U)) {z : V} (hz : (φ z).val (closedPoint ℂ) ∈ U)
      (hp : z ∈ S p) : AnalyticAt ℂ (fun z ↦ (φ z).val.coordinateValue M (t p) s) z := by
    simp only [Scheme.Hom.coordinateValue_def]
    exact isAnalyticFamilyAt_iff.1 (hφ z) (U ⊓ O p) ⟨hz, hp⟩ _
  have hchange {U : X.Opens} (s : Γ(M, U)) {p q z : V} (hp : z ∈ S p) (hq : z ∈ S q) :
      (φ z).val.coordinateValue M (t q) s =
        (φ z).val.coordinateValue M (t p) s * (φ z).val.coordinateValue M (t q) (σ p) :=
    Scheme.Hom.coordinateValue_eq_mul _ M (t p) (t q) (htop hp) (htop hq) s
  have hself {p z : V} (hp : z ∈ S p) : (φ z).val.coordinateValue M (t p) (σ p) = 1 :=
    Scheme.Hom.coordinateValue_trivializationGenerator _ M (t p) (htop hp)
  -- The transition functions are holomorphic, so they split.
  obtain ⟨g, hg, hg₀, hgt⟩ := exists_differentiableOn_eq_mul_of_cocycle_of_iUnion_eq_univ hS
    (Set.iUnion_eq_univ_iff.2 fun p ↦ ⟨p, ht p⟩)
    (g := fun p q z ↦ (φ z).val.coordinateValue M (t q) (σ p))
    (fun p q z hz ↦ (han q (σ p) hz.1 hz.2).differentiableAt.differentiableWithinAt)
    (fun p q z hz h ↦ one_ne_zero (α := ℂ) <| by
      rw [← hself hz.1, hchange (σ p) hz.2 hz.1, h, zero_mul])
    fun p q r z hz ↦ (hchange (σ p) hz.1.2 hz.2).symm
  -- The value of a section, computed in any of the trivializations.
  have hval {U : X.Opens} (s : Γ(M, U)) {p z : V} (hp : z ∈ S p) :
      (φ z).val.coordinateValue M (t z) s * g z z =
        (φ z).val.coordinateValue M (t p) s * g p z := by
    rw [hgt p z z ⟨hp, ht z⟩, ← mul_assoc, ← hchange s hp (ht z)]
  exact ⟨{
    value := fun s z ↦ (φ z).val.coordinateValue M (t z) s * g z z
    value_add := fun s s' z ↦ by rw [Scheme.Hom.coordinateValue_add, add_mul]
    value_smul := fun r s z ↦ by rw [Scheme.Hom.coordinateValue_smul, mul_assoc]
    value_res := fun i s z hz ↦ by rw [Scheme.Hom.coordinateValue_res _ M (t z) i (htop hz)]
    analyticAt_value := fun {U} s w hw ↦ by
      refine ((han w s hw (ht w)).mul ((hg w).analyticAt_of_finiteDimensional
        ((hS w).mem_nhds (ht w)))).congr ?_
      filter_upwards [(hS w).mem_nhds (ht w)] with z hz using (hval s hz).symm
    exists_value_ne_zero := fun z ↦ ⟨O z, ht z, σ z, by
      rw [hself (ht z), one_mul]
      exact hg₀ z z (ht z)⟩ }⟩

end TauCeti.SchemePointTopology
