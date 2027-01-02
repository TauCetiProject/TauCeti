/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import TauCeti.Algebra.Module.Submodule.Unitization
import TauCeti.Analysis.Normed.Algebra.Unitization.Basic
import TauCeti.Analysis.Normed.Ring.Completion
import TauCeti.Topology.Algebra.Module.Spaces.CharacterSpace
import TauCeti.Topology.Algebra.Ring.Completion
import TauCeti.Topology.Algebra.Ring.MaximalIdeals

/-!
# Wiener's criterion for closed ideals with local units

A proper closed ideal in a commutative complex seminormed algebra misses some element
of any dense set. If that element has a local unit modulo the ideal, the closure of the
ideal in the completion misses it too, and a maximal ideal of the completed unitization
gives a character vanishing on the original ideal. In a normed algebra with summable
geometric series, such as a Banach algebra, the ideal need not be closed.

For the group algebra the intended parameter space is the Pontryagin dual, acting
by Fourier evaluation. The compact-support density and Fourier local unit hypotheses
are explicit. Compare Fulsche–Galke, *Quantum harmonic analysis on locally compact
abelian groups*, [arXiv:2308.02078](https://arxiv.org/abs/2308.02078), Theorem 6.10,
p. 32, for the conclusion about translates.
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

/-- In a commutative complex normed algebra with summable geometric series, such as a
Banach algebra, let an ideal miss an element `f` and contain `f - e * f`. Then a character
annihilates the ideal and takes the value one at `e`. The ideal need not be closed. -/
theorem exists_character_eq_one_of_sub_mul_mem {A : Type*} [NonUnitalNormedCommRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [HasSummableGeomSeries A] (J : Submodule ℂ A)
    (hmul : ∀ a b : A, b ∈ J → a * b ∈ J) {f e : A} (hf : f ∉ J) (he : f - e * f ∈ J) :
    ∃ χ : characterSpace ℂ A, χ e = 1 ∧ ∀ a ∈ J, χ a = 0 := by
  have : SMulCommClass ℂ A A := ⟨fun c a b ↦ by
    rw [smul_eq_mul, smul_eq_mul, mul_comm a b, mul_comm a (c • b), smul_mul_assoc]⟩
  -- The colon ideal consists of the multipliers taking f into J.
  let I := (J.unitizationIdeal hmul).colon {(f : Unitization ℂ A)}
  let K := I.comap (unitizationAlgEquiv ℂ (𝕜 := ℂ) (A := A)).toRingEquiv.toRingHom
  have mem_K (x : WithLp 1 (Unitization ℂ A)) :
      x ∈ K ↔ ofLp x * (f : Unitization ℂ A) ∈ J.unitizationIdeal hmul := by
    simp [K, I, Ideal.mem_comap, mem_colon_singleton]
  have hK : 1 ∉ closure (K : Set (WithLp 1 (Unitization ℂ A))) := by
    apply K.closure.ne_top_iff_one.mp
    apply K.closure_ne_top_of_isOpen_isUnit Units.isOpen
    rw [Ideal.ne_top_iff_one, mem_K, unitization_ofLp_one, one_mul]
    simpa using hf
  obtain ⟨φ, hφ⟩ := K.exists_character_of_one_notMem_closure hK
  have heK : 1 - unitizationInrL ℂ A e ∈ K := by
    rw [mem_K, unitizationInrL_apply]
    simpa [sub_mul, ← Unitization.inr_mul, ← Unitization.inr_sub] using he
  have hχ : φ (unitizationInrL ℂ A e) = 1 := by
    symm
    simpa [sub_eq_zero] using hφ _ heK
  -- Restriction to A is nonzero because 1 - e belongs to K.
  obtain ⟨χ, hχapp⟩ := CharacterSpace.exists_comp_of_apply_ne_zero φ (unitizationInrL ℂ A)
    (unitizationInrL_mul ℂ A) (e := e) (hχ.trans_ne one_ne_zero)
  refine ⟨χ, (hχapp e).trans hχ, fun a ha ↦ (hχapp a).trans (hφ _ ?_)⟩
  rw [mem_K, unitizationInrL_apply, ofLp_toLp, ← Unitization.inr_mul]
  simpa [mul_comm a f] using hmul f a ha

/-- In a commutative complex seminormed algebra, let a closed ideal miss an element `f`
and contain `f - e * f`. Then a character annihilates the ideal and takes the value one
at `e`. The algebra need not be Hausdorff or complete. -/
theorem exists_character_eq_one_of_isClosed_of_sub_mul_mem {A : Type*}
    [NonUnitalSeminormedCommRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    (J : Submodule ℂ A) (hJ : IsClosed (J : Set A)) (hmul : ∀ a b : A, b ∈ J → a * b ∈ J)
    {f e : A} (hf : f ∉ J) (he : f - e * f ∈ J) :
    ∃ χ : characterSpace ℂ A, χ e = 1 ∧ ∀ a ∈ J, χ a = 0 := by
  let : NonUnitalNormedCommRing (Completion A) :=
    { (inferInstance : NonUnitalNormedRing (Completion A)) with
      mul_comm := fun a b ↦ Completion.induction_on₂ a b
        (isClosed_eq (by fun_prop) (by fun_prop)) fun a b ↦ by
          simp only [← Completion.coe_mul', mul_comm] }
  let i : A →L[ℂ] Completion A := Completion.toComplL
  have himul (a b : A) : i (a * b) = i a * i b := Completion.coe_mul' a b
  let I := (J.map i.toLinearMap).topologicalClosure
  have hJI {a : A} (ha : a ∈ J) : i a ∈ I := subset_closure (mem_map_of_mem ha)
  have hmulI (a b : Completion A) (hb : b ∈ I) : a * b ∈ I := by
    induction a using Completion.induction_on with
    | hp => exact (isClosed_topologicalClosure _).preimage (by fun_prop)
    | ih a =>
      refine map_mem_closure (f := fun y ↦ (a : Completion A) * y) (by fun_prop) hb ?_
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨a * b, hmul a b hb, himul a b⟩
  -- A closed set is the preimage of the closure of its image in the completion.
  have hfI : i f ∉ I := by
    rwa [← SetLike.mem_coe, ← hJ.closure_eq,
      (Completion.isUniformInducing_coe A).isInducing.closure_eq_preimage_closure_image] at hf
  obtain ⟨χ, hχe, hχ⟩ := I.exists_character_eq_one_of_sub_mul_mem hmulI hfI
    (by simpa only [map_sub, himul] using hJI he)
  obtain ⟨ψ, hψ⟩ := CharacterSpace.exists_comp_of_apply_ne_zero χ i himul
    (hχe.trans_ne one_ne_zero)
  exact ⟨ψ, (hψ e).trans hχe, fun a ha ↦ (hψ a).trans (hχ _ (hJI ha))⟩

end Submodule

namespace IsLeast

/-- In a commutative complex seminormed algebra in which the elements admitting a local
unit are dense, the closed ideal generated by a family is the whole algebra exactly when
its members have no common character zero. Here an ideal is a complex subspace stable under
multiplication by arbitrary elements. -/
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
      obtain ⟨χ, -, hχ⟩ := J.exists_character_eq_one_of_isClosed_of_sub_mul_mem hclosed hmul
        (e := e) hf (by simp [he])
      obtain ⟨a, ha, hne⟩ := h χ
      exact hne (hχ a (hF ha))
    exact SetLike.coe_set_eq.mp (hclosed.closure_eq.symm.trans (hd.mono hsub).closure_eq)

/-- Wiener's criterion with explicit transform hypotheses. Let the characters indexed by
`X` exhaust the character space of `A`, and let their joint transform be injective. Suppose
that the elements whose transform has compact support are dense in `A`, and that for every
compact subset of `X` some element has transform equal to one there. Then the closed ideal
generated by a family is all of `A` exactly when the transforms of its members have no
common zero in `X`. -/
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
  have : IsScalarTower ℂ A A := ⟨fun c a b ↦ hinj (by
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
