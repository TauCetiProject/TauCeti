/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.DirectSum
public import TauCeti.Algebra.Lie.HighestWeight.Verma.Bruhat
public import TauCeti.GroupTheory.Coxeter.Bruhat.Complex
import Mathlib.Data.Int.Order.Units
import TauCeti.Algebra.Lie.DirectSum

/-!
# The Bernstein–Gelfand–Gelfand complex

Let `L` be a Lie algebra over a field `K` of characteristic zero with nondegenerate Killing form,
`H` a splitting Cartan subalgebra and `b` a base of the root system, and let `lam` be a dominant
integral weight. Write `w·lam = w(lam + ρ) - ρ` for the dot action of the Weyl group. The
Bernstein–Gelfand–Gelfand complex of `lam` has in degree `i` the direct sum of the Verma modules
`M(w·lam)` over the elements `w` of length `i` of the Weyl group. Its differential is the
differential `CoxeterSystem.bruhatDifferential` of this family of Verma modules along the Bruhat
order: the component `M(w·lam) → M(u·lam)` is `ε u w` times the transition map
`TauCeti.VermaModule.dotTransition` when `u ≤ w` in the Bruhat order, and zero otherwise, and for
balanced signs `ε` it is a chain complex of `U(L)`-modules. Its augmentation sends the term of
degree zero, `M(1·lam)`, onto the irreducible quotient `L(lam)` of `M(lam)`.

The augmented complex is exact in degree zero, because the kernel of `M(lam) → L(lam)` is the sum
of the images of the `M(s·lam)` over the simple reflections `s`
(`TauCeti.IsDominantIntegral.ker_irreducibleQuotientMk_eq_iSup_range_dotHom`, which rests on
`TauCeti.ker_irreducibleQuotientMk_eq_iSup_range_simpleRootVermaHom`); so the augmentation
identifies the homology of the complex in degree zero with `L(lam)`.

When `w` is one longer than `u`, the component `M(w·lam) → M(u·lam)` is nonzero exactly when
`w = s_β u` for a positive root `β`, and under the identifications of both Verma modules with
`U(n⁻)` it is right multiplication by an element of `U(n⁻)` of weight `w·lam - u·lam`. If the base
has a single simple root `αᵢ`, the augmented complex is the exact sequence
`0 → M(sᵢ·lam) → M(1·lam) → L(lam) → 0`. Exactness in positive degrees in higher rank is not
proved here.

## Main definitions

* `TauCeti.bggDifferential`: the differential.
* `TauCeti.IsDominantIntegral.bggComplex`: the complex, as a chain complex of `U(L)`-modules, with
  its terms and differentials `TauCeti.IsDominantIntegral.bggComplex_X` and
  `TauCeti.IsDominantIntegral.bggComplex_d`.
* `TauCeti.bggAugmentation`: the augmentation onto `L(lam)`.

## Main results

* `TauCeti.IsDominantIntegral.bggDifferential_comp_bggDifferential`: the differential squares to
  zero.
* `TauCeti.IsDominantIntegral.exact_bggDifferential_bggAugmentation`,
  `TauCeti.IsDominantIntegral.exact_bggComplex_d_bggAugmentation` and
  `TauCeti.surjective_bggAugmentation`: **the augmented complex is exact in degree zero**.
* `TauCeti.isHighestWeightVector_bggAugmentation_lof_vermaGenerator`: the augmentation sends the
  generator to a highest weight vector.
* `TauCeti.IsDominantIntegral.component_comp_bggDifferential_comp_lof_ne_zero_iff` and
  `TauCeti.exists_component_bggDifferential_lof_eq_mul`: **the components of the differential**.
* `TauCeti.exists_dotHom_component_bggDifferential_zero_lof_eq_smul`: along a simple root, the
  component into degree zero, followed by the embedding of `M(1·lam)` in `M(lam)`, is a nonzero
  multiple of `TauCeti.simpleRootVermaHom`.
* `TauCeti.IsDominantIntegral.injective_bggDifferential_zero_of_subsingleton`: **the resolution in
  rank one**.

## References

* J. Bernstein, I. M. Gelfand and S. I. Gelfand, *Differential operators on the base affine space
  and a study of 𝔤-modules*, in *Lie Groups and their Representations* (Budapest, 1971), Halsted
  (1975), 21–64, §10.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §§6.1–6.3.
* O. T. R. Jones, *An analogue of the BGG resolution for locally analytic principal series*,
  J. Number Theory 131 (2011), 1616–1640, §5, display (4).
-/

public section

namespace TauCeti

open LieAlgebra _root_.LieModule Module TauCeti.UniversalEnvelopingAlgebra VermaModule
open scoped _root_.DirectSum

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)

local notation "U" => _root_.UniversalEnvelopingAlgebra K L

/-- **The differential of the Bernstein–Gelfand–Gelfand complex**, from the direct sum of the
Verma modules `M(w·lam)` over the elements `w` of length `i + 1` of the Weyl group to the direct sum
over those of length `i`, for signs `ε`: the differential `CoxeterSystem.bruhatDifferential` of the
Verma modules `M(w·lam)` with the transition maps. Its component `M(w·lam) → M(u·lam)` is `ε u w`
times the transition map `TauCeti.VermaModule.dotTransition` when `u ≤ w` in the Bruhat order, and
zero otherwise. -/
noncomputable def bggDifferential
    (ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ) (i : ℕ) :
    (⨁ w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i + 1},
      VermaModule b (dotAction (IsKilling.rootSystem H) b w lam)) →ₗ[U]
    ⨁ u : {u // (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = i},
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam) :=
  (weylCoxeterSystem (IsKilling.rootSystem H) b).bruhatDifferential
    (fun u w ↦ lieModuleHomEquiv (cyclicModule_ι_smul _) (cyclicModule_ι_smul _)
      (dotTransition b lam u w)) ε i

variable {b lam}

/-- **The BGG complex is a complex**: for `lam` dominant integral and balanced signs, two
consecutive differentials compose to zero. -/
theorem IsDominantIntegral.bggDifferential_comp_bggDifferential (hlam : IsDominantIntegral b lam)
    {ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ}
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) (i : ℕ) :
    bggDifferential b lam ε i ∘ₗ bggDifferential b lam ε (i + 1) = 0 :=
  CoxeterSystem.bruhatDifferential_comp_bruhatDifferential (f := fun u w ↦
    lieModuleHomEquiv (cyclicModule_ι_smul _) (cyclicModule_ι_smul _) (dotTransition b lam u w))
    _ hε (fun _ _ _ huv hvw _ _ ↦ LinearMap.ext fun x ↦ by
      simpa only [LinearMap.comp_apply, coe_lieModuleHomEquiv, LieModuleHom.comp_apply] using
        DFunLike.congr_fun (hlam.dotTransition_comp_dotTransition huv hvw) x) i

/-- **The Bernstein–Gelfand–Gelfand complex** of `U(L)`-modules, for `lam` dominant integral and
balanced signs `ε`: in degree `i` the direct sum of the Verma modules `M(w·lam)` over the elements
`w` of length `i` of the Weyl group, with the differential `TauCeti.bggDifferential`. -/
@[expose]
noncomputable def IsDominantIntegral.bggComplex (hlam : IsDominantIntegral b lam)
    {ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ}
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) :
    ChainComplex (ModuleCat.{max u v} U) ℕ :=
  ChainComplex.of (fun i ↦ ModuleCat.of U
      (⨁ w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i},
        VermaModule b (dotAction (IsKilling.rootSystem H) b w lam)))
    (fun i ↦ ModuleCat.ofHom (bggDifferential b lam ε i)) fun i ↦ by
      rw [← ModuleCat.ofHom_comp, hlam.bggDifferential_comp_bggDifferential hε,
        ModuleCat.ofHom_zero]

/-- The term of degree `i` of the BGG complex is the direct sum of the Verma modules `M(w·lam)` over
the elements `w` of length `i` of the Weyl group. -/
@[simp]
theorem IsDominantIntegral.bggComplex_X (hlam : IsDominantIntegral b lam)
    {ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ}
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) (i : ℕ) :
    (hlam.bggComplex hε).X i = ModuleCat.of U
      (⨁ w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i},
        VermaModule b (dotAction (IsKilling.rootSystem H) b w lam)) := by
  rw [bggComplex, ChainComplex.of_X]

/-- The differential of the BGG complex out of degree `i + 1` is `TauCeti.bggDifferential`. -/
@[simp]
theorem IsDominantIntegral.bggComplex_d (hlam : IsDominantIntegral b lam)
    {ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ}
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) (i : ℕ) :
    (hlam.bggComplex hε).d (i + 1) i = ModuleCat.ofHom (bggDifferential b lam ε i) := by
  simp only [bggComplex, ChainComplex.of_d]

variable (b lam) in
/-- **The augmentation of the BGG complex**, from its term of degree zero to the irreducible
quotient `L(lam)` of `M(lam)`. The identity is the only element of length zero of the Weyl group,
and on `M(1·lam)` the augmentation is the chosen embedding in `M(lam)` followed by the projection
`M(lam) → L(lam)`. -/
noncomputable def bggAugmentation :
    (⨁ u : {u // (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = 0},
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam)) →ₗ⁅K,L⁆
      irreducibleQuotient b lam :=
  (irreducibleQuotientMk b lam).comp ((dotHom b lam 1).comp
    (DirectSum.lieModuleComponent K _ L _
      (⟨1, CoxeterSystem.length_one _⟩ :
        {u // (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = 0})))

variable (b lam) in
/-- The augmentation of the BGG complex is the chosen embedding of the component in `M(1·lam)` in
`M(lam)`, followed by the projection `M(lam) → L(lam)`. -/
theorem bggAugmentation_apply
    (y : ⨁ u : {u // (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = 0},
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam)) :
    bggAugmentation b lam y = irreducibleQuotientMk b lam (dotHom b lam 1
      (DirectSum.component U _ _ ⟨1, CoxeterSystem.length_one _⟩ y)) := by
  -- Both projections onto the summand `M(1·lam)` are evaluation at `1`.
  rw [bggAugmentation, LieModuleHom.comp_apply, LieModuleHom.comp_apply,
    DirectSum.lieModuleComponent_apply, ← DirectSum.apply_eq_component]

section Lof

variable [DecidableEq (IsKilling.rootSystem H).weylGroup]
  {ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ}

/-- The differential of the BGG complex on the summand `M(w·lam)`: the sum over the elements `u ≤ w`
one shorter than `w` of `ε u w` times the transition map. -/
@[simp]
theorem bggDifferential_lof {i : ℕ}
    (w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i + 1})
    (x : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam)) :
    bggDifferential b lam ε i (DirectSum.lof U _ _ w x) =
      ∑ u ∈ (weylCoxeterSystem (IsKilling.rootSystem H) b).bruhatLevel w i,
        (ε u w : ℤ) • DirectSum.lof U _ (fun u : {u //
          (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = i} ↦
          VermaModule b (dotAction (IsKilling.rootSystem H) b u lam)) u
          (dotTransition b lam u w x) := by
  rw [bggDifferential, CoxeterSystem.bruhatDifferential_lof]
  simp only [coe_lieModuleHomEquiv]

/-- The differential of the BGG complex in degree zero sends `x ∈ M(w·lam)` to `ε 1 w` times its
image in `M(1·lam)`. -/
theorem bggDifferential_zero_lof
    (w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = 0 + 1})
    (x : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam)) :
    bggDifferential b lam ε 0 (DirectSum.lof U _ _ w x) =
      (ε 1 w : ℤ) • DirectSum.lof U _ (fun u : {u //
          (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = 0} ↦
          VermaModule b (dotAction (IsKilling.rootSystem H) b u lam))
        ⟨1, CoxeterSystem.length_one _⟩ (dotTransition b lam 1 w x) := by
  rw [bggDifferential_lof, CoxeterSystem.bruhatLevel_zero, Finset.sum_singleton]

variable (b lam) in
/-- The augmentation of the BGG complex on `M(1·lam)`: the chosen embedding in `M(lam)` followed by
the projection `M(lam) → L(lam)`. -/
@[simp]
theorem bggAugmentation_lof (x : VermaModule b (dotAction (IsKilling.rootSystem H) b 1 lam)) :
    bggAugmentation b lam (DirectSum.lof U _ (fun u : {u //
        (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = 0} ↦
        VermaModule b (dotAction (IsKilling.rootSystem H) b u lam)) ⟨1, CoxeterSystem.length_one _⟩
        x) =
      irreducibleQuotientMk b lam (dotHom b lam 1 x) := by
  rw [bggAugmentation_apply, DirectSum.component.lof_self]

/-- The component `M(w·lam) → M(u·lam)` of the BGG differential is `ε u w` times the transition map
if `u ≤ w` in the Bruhat order, and zero otherwise. -/
theorem component_bggDifferential_lof {i : ℕ}
    (u : {u // (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = i})
    (w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i + 1})
    [Decidable ((weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u w)]
    (x : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam)) :
    DirectSum.component U _ _ u (bggDifferential b lam ε i (DirectSum.lof U _ _ w x)) =
      if (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u w then
        (ε u w : ℤ) • dotTransition b lam u w x else 0 := by
  have h := CoxeterSystem.component_bruhatDifferential_lof
    (weylCoxeterSystem (IsKilling.rootSystem H) b) (f := fun u w ↦
      lieModuleHomEquiv (cyclicModule_ι_smul _) (cyclicModule_ι_smul _) (dotTransition b lam u w))
    (ε := ε) w u x
  simp only [coe_lieModuleHomEquiv] at h
  exact h

end Lof

/-! ### The components of the differential -/

section Components

/-- **The components of the BGG differential are right multiplications in `U(n⁻)`.** Under the
identifications of `M(w·lam)` and `M(u·lam)` with `U(n⁻)`, the component `M(w·lam) → M(u·lam)` of
the BGG differential is right multiplication by an element `a` of `U(n⁻)` of weight
`w·lam - u·lam`: `⁅ι x, a⁆ = (w·lam - u·lam)(x) a` in `U(L)` for `x` in the Cartan subalgebra. -/
theorem exists_component_bggDifferential_lof_eq_mul [DecidableEq (IsKilling.rootSystem H).weylGroup]
    (ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ) {i : ℕ}
    (u : {u // (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = i})
    (w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i + 1}) :
    ∃ a : _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b),
      (∀ x : H, ⁅_root_.UniversalEnvelopingAlgebra.ι K (x : L),
        UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl a⁆ =
          (dotAction (IsKilling.rootSystem H) b w lam -
            dotAction (IsKilling.rootSystem H) b u lam) x •
              UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl a) ∧
      ∀ y, DirectSum.component U _ _ u (bggDifferential b lam ε i
        (DirectSum.lof U _ _ w (universalEnvelopingEquivVermaModule b _ y))) =
          universalEnvelopingEquivVermaModule b _ (y * a) := by
  -- The component is `U(L)`-linear, so it is a homomorphism `ψ` of Lie modules.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam) →ₗ⁅K,L⁆
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam), ∀ z, DirectSum.component U _ _ u
        (bggDifferential b lam ε i (DirectSum.lof U _ _ w z)) = ψ z :=
    ⟨(lieModuleHomEquiv (cyclicModule_ι_smul _) (cyclicModule_ι_smul _)).symm
      (DirectSum.component U _ (fun u : {u //
          (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = i} ↦
          VermaModule b (dotAction (IsKilling.rootSystem H) b u lam)) u ∘ₗ
        bggDifferential b lam ε i ∘ₗ DirectSum.lof U _ (fun w : {w //
          (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i + 1} ↦
          VermaModule b (dotAction (IsKilling.rootSystem H) b w lam)) w),
      fun z ↦ by rw [coe_lieModuleHomEquiv_symm, LinearMap.comp_apply, LinearMap.comp_apply]⟩
  refine ⟨(universalEnvelopingEquivVermaModule b _).symm (ψ (vermaGenerator b _)),
    ψ.lie_ι_map_symm_universalEnvelopingEquivVermaModule, fun y ↦ ?_⟩
  rw [hψ, LieModuleHom.apply_universalEnvelopingEquivVermaModule]

/-- **The nonzero components of the BGG differential.** For `lam` dominant integral, the component
`M(w·lam) → M(u·lam)` of the BGG differential, between elements of lengths `i + 1` and `i`, is
nonzero exactly when `w = s_β u` for a positive root `β`. -/
theorem IsDominantIntegral.component_comp_bggDifferential_comp_lof_ne_zero_iff
    (hlam : IsDominantIntegral b lam) [DecidableEq (IsKilling.rootSystem H).weylGroup]
    (ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ) {i : ℕ}
    (u : {u // (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = i})
    (w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = i + 1}) :
    DirectSum.component U _ _ u ∘ₗ bggDifferential b lam ε i ∘ₗ DirectSum.lof U _ _ w ≠ 0 ↔
      ∃ β ∈ posRoots (IsKilling.rootSystem H) b,
        (w : (IsKilling.rootSystem H).weylGroup) =
          RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β * u := by
  classical
  have hlen : (weylCoxeterSystem (IsKilling.rootSystem H) b).length w =
      (weylCoxeterSystem (IsKilling.rootSystem H) b).length u + 1 := by
    rw [w.property, u.property]
  simp only [mem_posRoots]
  rw [← RootPairing.bruhatLE_iff_exists_isPos_of_length_eq_add_one _ b hlen]
  refine ⟨fun h ↦ by_contra fun hle ↦ h (LinearMap.ext fun x ↦ ?_), fun hle h ↦ ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, component_bggDifferential_lof, ite_eq_right hle,
      LinearMap.zero_apply]
  · have h1 := LinearMap.congr_fun h (vermaGenerator b _)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, component_bggDifferential_lof, ite_eq_left hle,
      LinearMap.zero_apply] at h1
    have h2 := congrArg ((ε u w : ℤ) • ·) h1
    simp only [smul_smul, Int.units_coe_mul_self, one_smul, smul_zero] at h2
    exact (isHighestWeightVector_vermaGenerator b _).ne_zero
      ((injective_iff_map_eq_zero _).mp (hlam.injective_dotTransition hle) _ h2)

end Components

section Exact

/-- On the summand `M(w·lam)` in degree one, the BGG differential followed by the embedding of
`M(1·lam)` in `M(lam)` is `ε 1 w` times the embedding of `M(w·lam)`. -/
theorem dotHom_component_bggDifferential_zero_lof
    [DecidableEq (IsKilling.rootSystem H).weylGroup]
    {ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ}
    (w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = 0 + 1})
    (x : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam)) :
    dotHom b lam 1 (DirectSum.component U _ _ ⟨1, CoxeterSystem.length_one _⟩
      (bggDifferential b lam ε 0 (DirectSum.lof U _ _ w x))) =
      (ε 1 w : ℤ) • dotHom b lam w x := by
  rw [bggDifferential_zero_lof, map_zsmul, DirectSum.component.lof_self, map_zsmul,
    dotHom_one_dotTransition_apply]

variable (b lam) in
/-- The augmentation of the BGG complex is surjective. -/
theorem surjective_bggAugmentation : Function.Surjective (bggAugmentation b lam) := by
  classical
  intro m
  obtain ⟨m, rfl⟩ := irreducibleQuotientMk_surjective (b := b) (lam := lam) m
  obtain ⟨x, rfl⟩ := (bijective_dotHom_one b lam).2 m
  exact ⟨_, bggAugmentation_lof b lam x⟩

variable (b lam) in
/-- The augmentation of the BGG complex sends the generator of `M(1·lam)` to a highest weight
vector of `L(lam)`. -/
theorem isHighestWeightVector_bggAugmentation_lof_vermaGenerator
    [DecidableEq (IsKilling.rootSystem H).weylGroup] :
    IsHighestWeightVector b lam (bggAugmentation b lam (DirectSum.lof U _ (fun u : {u //
      (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = 0} ↦
        VermaModule b (dotAction (IsKilling.rootSystem H) b u lam)) ⟨1, CoxeterSystem.length_one _⟩
        (vermaGenerator b _))) := by
  obtain ⟨c, hc, h⟩ := exists_dotHom_one_vermaGenerator_eq_smul b lam
  rw [bggAugmentation_lof, h, map_smul, irreducibleQuotientMk_vermaGenerator]
  exact (isHighestWeightVector_irreducibleQuotientGenerator b lam).smul hc

/-- Along a simple root `αᵢ` on whose coroot `lam` takes a natural number value, the component
`M(sᵢ·lam) → M(1·lam)` of the BGG differential, followed by the embedding of `M(1·lam)` in `M(lam)`,
is a nonzero multiple of the map `TauCeti.simpleRootVermaHom` built from any nonzero `f`. -/
theorem exists_dotHom_component_bggDifferential_zero_lof_eq_smul
    [DecidableEq (IsKilling.rootSystem H).weylGroup] {i : H.root} (hi : i ∈ b.support) {n : ℕ}
    (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K)) {f : L}
    (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (hf0 : f ≠ 0)
    (ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ) :
    ∃ c : K, c ≠ 0 ∧ ∀ x, dotHom b lam 1 (DirectSum.component U _ _
      ⟨1, CoxeterSystem.length_one _⟩ (bggDifferential b lam ε 0 (DirectSum.lof U _ _
        ⟨RootPairing.weylGroup.ofIdx _ i, length_weylCoxeterSystem_ofIdx _ b hi⟩ x))) =
        c • simpleRootVermaHom hi hn f hf x := by
  obtain ⟨c, hc0, hc⟩ := exists_dotHom_ofIdx_eq_smul hi hn hf hf0
  refine ⟨((ε 1 (RootPairing.weylGroup.ofIdx _ i) : ℤ) : K) * c,
    mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hc0, fun x ↦ ?_⟩
  rw [dotHom_component_bggDifferential_zero_lof, hc, smul_apply,
    ← Int.cast_smul_eq_zsmul K, smul_smul]

/-- **The augmented BGG complex is exact in degree zero**: for `lam` dominant integral, the kernel
of the augmentation onto `L(lam)` is the image of the differential out of degree one. -/
theorem IsDominantIntegral.exact_bggDifferential_bggAugmentation (hlam : IsDominantIntegral b lam)
    (ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ) :
    Function.Exact (bggDifferential b lam ε 0) (bggAugmentation b lam) := by
  classical
  let one : {u // (weylCoxeterSystem (IsKilling.rootSystem H) b).length u = 0} :=
    ⟨1, CoxeterSystem.length_one _⟩
  have hd := dotHom_component_bggDifferential_zero_lof (b := b) (lam := lam) (ε := ε)
  have hker := hlam.ker_irreducibleQuotientMk_eq_iSup_range_dotHom
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · have hmem : dotHom b lam 1 (DirectSum.component U _ _ one y) ∈
        ⨆ w : {w // (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = 1},
          (dotHom b lam w).range := by
      rw [← hker, LieModuleHom.mem_ker, ← bggAugmentation_apply, hy]
    obtain ⟨z, hz⟩ : ∃ z, dotHom b lam 1
        (DirectSum.component U _ _ one (bggDifferential b lam ε 0 z)) =
          dotHom b lam 1 (DirectSum.component U _ _ one y) := by
      refine LieSubmodule.iSup_induction _ hmem (motive := fun m ↦ ∃ z, dotHom b lam 1
        (DirectSum.component U _ _ one (bggDifferential b lam ε 0 z)) = m) ?_ ?_ ?_
      · intro w m hm
        obtain ⟨x, rfl⟩ := (LieModuleHom.mem_range _ _).mp hm
        refine ⟨(ε 1 w : ℤ) • DirectSum.lof U _ _ w x, ?_⟩
        rw [map_zsmul, map_zsmul, map_zsmul, hd, smul_smul, Int.units_coe_mul_self, one_smul]
      · exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
      · rintro m m' ⟨z, rfl⟩ ⟨z', rfl⟩
        exact ⟨z + z', by rw [map_add, map_add, map_add]⟩
    refine ⟨z, DirectSum.ext_component U fun u ↦ ?_⟩
    obtain rfl : u = one := Subtype.ext ((CoxeterSystem.length_eq_zero_iff _).mp u.property)
    exact injective_dotHom_one b lam hz
  · rintro ⟨z, rfl⟩
    rw [bggAugmentation_apply, ← LieModuleHom.mem_ker, hker]
    induction z using DirectSum.induction_on with
    | zero => simp
    | of w x =>
      rw [← DirectSum.lof_eq_of U, hd]
      exact zsmul_mem (LieSubmodule.mem_iSup_of_mem w ((LieModuleHom.mem_range _ _).mpr ⟨x, rfl⟩)) _
    | add z z' hz hz' => rw [map_add, map_add, map_add]; exact add_mem hz hz'

/-- **The augmented BGG complex is exact in degree zero**, for the bundled complex: for `lam`
dominant integral, the kernel of the augmentation onto `L(lam)` is the image of the differential
of `TauCeti.IsDominantIntegral.bggComplex` out of degree one. With the surjectivity of the
augmentation (`TauCeti.surjective_bggAugmentation`), the augmentation identifies the homology of the
complex in degree zero with `L(lam)`. -/
theorem IsDominantIntegral.exact_bggComplex_d_bggAugmentation (hlam : IsDominantIntegral b lam)
    {ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ}
    (hε : (weylCoxeterSystem (IsKilling.rootSystem H) b).IsBalancedSign ε) :
    Function.Exact ((hlam.bggComplex hε).d 1 0).hom (bggAugmentation b lam) := by
  have hd : (hlam.bggComplex hε).d 1 0 = ModuleCat.ofHom (bggDifferential b lam ε 0) :=
    hlam.bggComplex_d hε 0
  rw [hd]
  exact hlam.exact_bggDifferential_bggAugmentation ε

end Exact

/-! ### Rank one -/

/-- **The BGG resolution in rank one.** If the base has at most one simple root and `lam` is
dominant integral, the BGG differential out of degree one is injective. Every element of the Weyl
group then has length at most one (`CoxeterSystem.length_le_one_of_subsingleton`), so the complex
vanishes in degrees two and above. For a simple root `αᵢ`, the reflection `sᵢ` is the only element
of length one (`CoxeterSystem.length_eq_one_iff_of_subsingleton` and
`TauCeti.weylCoxeterSystem_simple`), so the term of degree one is the single summand `M(sᵢ·lam)`.
With the exactness of the augmented complex in degree zero, the augmented complex is then the exact
sequence `0 → M(sᵢ·lam) → M(1·lam) → L(lam) → 0`. -/
theorem IsDominantIntegral.injective_bggDifferential_zero_of_subsingleton [Subsingleton b.support]
    (hlam : IsDominantIntegral b lam)
    (ε : (IsKilling.rootSystem H).weylGroup → (IsKilling.rootSystem H).weylGroup → ℤˣ) :
    Function.Injective (bggDifferential b lam ε 0) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ DirectSum.ext_component U fun w ↦ ?_
  -- The term of degree one is the single summand `M(w·lam)`.
  have hy' : DirectSum.lof U _ _ w (DirectSum.component U _ _ w y) = y :=
    DirectSum.ext_component U fun w' ↦ by
      obtain ⟨i, -⟩ := (CoxeterSystem.length_eq_one_iff _).mp w.property
      obtain rfl : w = w' := Subtype.ext <|
        ((CoxeterSystem.length_eq_one_iff_of_subsingleton _ i).mp w.property).trans
          ((CoxeterSystem.length_eq_one_iff_of_subsingleton _ i).mp w'.property).symm
      rw [DirectSum.component.lof_self]
  rw [← hy', bggDifferential_zero_lof] at hy
  have h1 := congrArg (fun z ↦ (ε 1 w : ℤ) •
    DirectSum.component U _ _ ⟨1, CoxeterSystem.length_one _⟩ z) hy
  simp only [map_zsmul, DirectSum.component.lof_self, smul_smul, Int.units_coe_mul_self, one_smul,
    map_zero, smul_zero] at h1
  rw [map_zero]
  exact (injective_iff_map_eq_zero _).mp
    (hlam.injective_dotTransition (CoxeterSystem.one_bruhatLE _ _)) _ h1

end TauCeti
