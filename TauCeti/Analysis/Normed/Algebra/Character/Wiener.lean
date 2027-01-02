/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Topology.Algebra.Module.Spaces.CharacterSpace
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.RingTheory.Ideal.Colon
import TauCeti.Algebra.Module.Submodule.Unitization
import TauCeti.Analysis.Normed.Algebra.Unitization.Basic
import TauCeti.Topology.Algebra.Ring.Completion
import TauCeti.Topology.Algebra.Ring.MaximalIdeals

/-!
# Wiener's criterion for closed ideals with local units

A proper closed ideal in a commutative complex seminormed algebra misses some element
of any dense set. If that element admits a local unit, a maximal ideal of the
completed unitization of the separation quotient gives a character vanishing on the
original ideal.

For the group algebra the intended parameter space is the Pontryagin dual, acting
by Fourier evaluation. The compact-support density and Fourier local unit hypotheses
are explicit. Compare Fulsche–Galke, *Quantum harmonic analysis on locally compact
abelian groups*, Theorem 6.10, p. 32, for the conclusion about translates.
-/

public section

open WeakDual WithLp UniformSpace

/-- An ideal in a commutative complex seminormed algebra lies in the kernel of a
continuous character if its closure misses one. The algebra need not be Hausdorff or
complete. -/
theorem Ideal.exists_character_of_one_notMem_closure {B : Type*} [SeminormedCommRing B]
    [NormedAlgebra ℂ B] (K : Ideal B) (hK : (1 : B) ∉ closure (K : Set B)) :
    ∃ χ : characterSpace ℂ B, ∀ x ∈ K, χ x = 0 := by
  have hmap : K.map Completion.coeRingHom ≠ ⊤ :=
    ne_top_of_le_ne_top (TauCeti.map_completion_ne_top_of_isClosed
      K.isClosed_topologicalClosure ((Ideal.ne_top_iff_one _).mpr hK))
      (Ideal.map_mono K.le_topologicalClosure)
  obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal _ hmap
  obtain ⟨χ, hχ⟩ := CharacterSpace.exists_comp_of_apply_ne_zero M.toCharacterSpace
    Completion.toComplL
    (fun x y ↦ Completion.coe_mul x y) (e := 1) (by simp [Completion.coe_one])
  refine ⟨χ, fun x hx ↦ (hχ x).trans ?_⟩
  exact M.toCharacterSpace_apply_eq_zero_of_mem (hKM (Ideal.mem_map_of_mem _ hx))

namespace Submodule

variable {A : Type*} [NonUnitalNormedCommRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A]

private theorem exists_character_eq_one_aux (J : Submodule ℂ A)
    (hJ : CompleteSpace A ∨ IsClosed (J : Set A))
    (hmul : ∀ a b : A, b ∈ J → a * b ∈ J) {f e : A} (hf : f ∉ J) (he : e * f = f) :
    ∃ χ : characterSpace ℂ A, χ e = 1 ∧ ∀ a ∈ J, χ a = 0 := by
  let : SMulCommClass ℂ A A := ⟨fun c a b ↦ by
    rw [smul_eq_mul, smul_eq_mul, mul_comm a b, mul_comm a (c • b), smul_mul_assoc]⟩
  -- The colon ideal consists of the multipliers taking f into J.
  let I := (J.unitizationIdeal hmul).colon {(f : Unitization ℂ A)}
  let K := I.comap (unitizationAlgEquiv ℂ (𝕜 := ℂ) (A := A)).toRingEquiv.toRingHom
  have mem_K (x : WithLp 1 (Unitization ℂ A)) :
      x ∈ K ↔ ofLp x * (f : Unitization ℂ A) ∈ J.unitizationIdeal hmul := by
    simp [K, I, Ideal.mem_comap, mem_colon_singleton]
  -- Open units suffice in the complete case. Otherwise use continuity of x ↦ xf.
  have hK : 1 ∉ closure (K : Set (WithLp 1 (Unitization ℂ A))) := by
    rcases hJ with hA | hclosed
    · apply K.closure.ne_top_iff_one.mp
      apply K.closure_ne_top_of_isOpen_isUnit Units.isOpen
      rw [Ideal.ne_top_iff_one, mem_K, unitization_ofLp_one, one_mul]
      simpa using hf
    · intro h1
      have hmap : Set.MapsTo (fun x ↦ unitizationSndL ℂ A (x * unitizationInrL ℂ A f))
          (K : Set (WithLp 1 (Unitization ℂ A))) (J : Set A) := by
        intro x hx
        simpa [unitizationSndL_apply, unitizationInrL_apply] using
          (mem_unitizationIdeal.mp ((mem_K x).mp hx)).2
      have hmem := map_mem_closure (by fun_prop) h1 hmap
      apply hf
      simpa [hclosed.closure_eq, unitizationSndL_apply, unitizationInrL_apply] using hmem
  obtain ⟨φ, hφ⟩ := K.exists_character_of_one_notMem_closure hK
  have heK : 1 - unitizationInrL ℂ A e ∈ K := by
    rw [mem_K, unitizationInrL_apply]
    simp [sub_mul, ← Unitization.inr_mul, he]
  have hχ : φ (unitizationInrL ℂ A e) = 1 := by
    symm
    simpa [sub_eq_zero] using hφ _ heK
  -- Restriction to A is nonzero because 1 - e belongs to K.
  obtain ⟨χ, hχapp⟩ := CharacterSpace.exists_comp_of_apply_ne_zero φ (unitizationInrL ℂ A)
    (unitizationInrL_mul ℂ A) (e := e) (hχ.trans_ne one_ne_zero)
  refine ⟨χ, (hχapp e).trans hχ, fun a ha ↦ (hχapp a).trans (hφ _ ?_)⟩
  rw [mem_K, unitizationInrL_apply, ofLp_toLp, ← Unitization.inr_mul]
  simpa [mul_comm a f] using hmul f a ha

/-- If a closed ideal misses an element with a local unit, a character annihilates
the ideal and takes the value one at that local unit. The algebra need not be Hausdorff or
complete. -/
theorem exists_character_eq_one_of_isClosed_of_mul_eq_self {A : Type*}
    [NonUnitalSeminormedCommRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    (J : Submodule ℂ A) (hJ : IsClosed (J : Set A)) (hmul : ∀ a b : A, b ∈ J → a * b ∈ J)
    {f e : A} (hf : f ∉ J) (he : e * f = f) :
    ∃ χ : characterSpace ℂ A, χ e = 1 ∧ ∀ a ∈ J, χ a = 0 := by
  let π := SeparationQuotient.mkCLM ℂ A
  have hπ : Function.Surjective π := SeparationQuotient.surjective_mk
  have hπmul (a b : A) : π (a * b) = π a * π b := SeparationQuotient.mk_mul a b
  have : IsScalarTower ℂ (SeparationQuotient A) (SeparationQuotient A) :=
    ⟨fun c ↦ hπ.forall₂.mpr fun a b ↦ by
      simp only [smul_eq_mul, ← hπmul, ← map_smul, smul_mul_assoc]⟩
  -- A closed ideal is a union of inseparability classes.
  have hmem (a : A) : π a ∈ J.map π.toLinearMap ↔ a ∈ J := by
    refine ⟨?_, mem_map_of_mem⟩
    rintro ⟨b, hb, hab⟩
    exact ((SeparationQuotient.mk_eq_mk.mp hab).mem_closed_iff hJ).mp hb
  have hpre : SeparationQuotient.mk ⁻¹' (J.map π.toLinearMap : Set (SeparationQuotient A)) = J :=
    Set.ext hmem
  have hclosed : IsClosed (J.map π.toLinearMap : Set (SeparationQuotient A)) := by
    rwa [← SeparationQuotient.isQuotientMap_mk.isClosed_preimage, hpre]
  obtain ⟨χ, hχe, hχ⟩ := exists_character_eq_one_aux _ (.inr hclosed)
    (hπ.forall₂.mpr fun a b hb ↦ hπmul a b ▸ (hmem _).mpr (hmul a b ((hmem b).mp hb)))
    ((hmem f).not.mpr hf) ((hπmul e f).symm.trans (congrArg π he))
  obtain ⟨ψ, hψ⟩ := CharacterSpace.exists_comp_of_apply_ne_zero χ π hπmul
    (hχe.trans_ne one_ne_zero)
  exact ⟨ψ, (hψ e).trans hχe, fun a ha ↦ (hψ a).trans (hχ _ ((hmem a).mpr ha))⟩

/-- If an ideal in a complete normed algebra misses an element with a local unit, a character
annihilates the ideal and takes the value one at that local unit. The ideal need not be
closed. -/
theorem exists_character_eq_one_of_mul_eq_self [CompleteSpace A] (J : Submodule ℂ A)
    (hmul : ∀ a b : A, b ∈ J → a * b ∈ J) {f e : A} (hf : f ∉ J) (he : e * f = f) :
    ∃ χ : characterSpace ℂ A, χ e = 1 ∧ ∀ a ∈ J, χ a = 0 :=
  J.exists_character_eq_one_aux (.inl inferInstance) hmul hf he

end Submodule

namespace IsLeast

/-- If elements admitting a local unit are dense, the closed ideal generated by a
family is the whole algebra exactly when its members have no common character zero.
Here an ideal is a complex subspace stable under multiplication by arbitrary elements. -/
theorem eq_top_iff_forall_character_exists_apply_ne_zero
    {A : Type*} [NonUnitalSeminormedCommRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    {F : Set A} {J : Submodule ℂ A}
    (hJ : IsLeast {L : Submodule ℂ A | IsClosed (L : Set A) ∧ F ⊆ L ∧
      ∀ a b : A, b ∈ L → a * b ∈ L} J)
    (hd : Dense {f : A | ∃ e : A, e * f = f}) :
    J = ⊤ ↔ ∀ χ : characterSpace ℂ A, ∃ f ∈ F, χ f ≠ 0 := by
  obtain ⟨⟨hclosed, hF, hmul⟩, hleast⟩ := hJ
  constructor
  · intro htop χ
    by_contra! hz
    have hle : J ≤ LinearMap.ker (CharacterSpace.toCLM χ).toLinearMap := by
      refine hleast ⟨(CharacterSpace.toCLM χ).isClosed_ker, ?_, ?_⟩
      · exact fun _ hf ↦ hz _ hf
      · intro a b hb
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          CharacterSpace.coe_toCLM] at hb ⊢
        rw [map_mul, hb, mul_zero]
    obtain ⟨a, ha⟩ := CharacterSpace.exists_ne_zero χ
    apply ha
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, CharacterSpace.coe_toCLM]
      using hle (show a ∈ J from htop ▸ Submodule.mem_top)
  · intro h
    have hsub : {f : A | ∃ e : A, e * f = f} ⊆ J := by
      rintro f ⟨e, he⟩
      by_contra hf
      obtain ⟨χ, -, hχ⟩ := J.exists_character_eq_one_of_isClosed_of_mul_eq_self hclosed hmul hf he
      obtain ⟨a, ha, hne⟩ := h χ
      exact hne (hχ a (hF ha))
    exact SetLike.coe_set_eq.mp (hclosed.closure_eq.symm.trans (hd.mono hsub).closure_eq)

/-- Wiener's criterion with explicit transform hypotheses. The characters indexed by
`X` exhaust the character space and their joint transform is injective. Compactly
supported transforms are dense and every compact set admits a transform equal to one
there. No support bound on the latter transform is needed. -/
theorem eq_top_iff_forall_exists_apply_ne_zero_of_dense_hasCompactSupport
    {A : Type*} [NonUnitalSeminormedRing A] [NormedSpace ℂ A]
    {F : Set A} {J : Submodule ℂ A}
    (hJ : IsLeast {L : Submodule ℂ A | IsClosed (L : Set A) ∧ F ⊆ L ∧
      ∀ a b : A, b ∈ L → a * b ∈ L} J)
    {X : Type*} [TopologicalSpace X] (eval : X → characterSpace ℂ A)
    (hsurj : Function.Surjective eval)
    (hinj : Function.Injective (fun f : A ↦ fun x ↦ eval x f))
    (hd : Dense {f : A | HasCompactSupport fun x ↦ eval x f})
    (hunit : ∀ K : Set X, IsCompact K → ∃ e : A, ∀ x ∈ K, eval x e = 1) :
    J = ⊤ ↔ ∀ x : X, ∃ f ∈ F, eval x f ≠ 0 := by
  -- Injectivity lets us check commutativity and scalar compatibility pointwise.
  let : NonUnitalSeminormedCommRing A := { ‹NonUnitalSeminormedRing A› with
    mul_comm := fun a b ↦ hinj (by
      funext x
      simp only [map_mul, mul_comm]) }
  let : IsScalarTower ℂ A A := ⟨fun c a b ↦ hinj (by
    funext x
    simp only [smul_eq_mul, map_mul, map_smul, mul_assoc])⟩
  refine (hJ.eq_top_iff_forall_character_exists_apply_ne_zero ?_).trans hsurj.forall
  refine hd.mono ?_
  intro f hf
  obtain ⟨e, he⟩ := hunit (tsupport fun x ↦ eval x f) hf
  refine ⟨e, hinj ?_⟩
  funext x
  dsimp only
  rw [map_mul]
  by_cases hx : eval x f = 0
  · simp [hx]
  · rw [he x (subset_tsupport _ hx), one_mul]

end IsLeast
