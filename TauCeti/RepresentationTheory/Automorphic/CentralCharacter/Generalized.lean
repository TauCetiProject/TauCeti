/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Field
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter
public import TauCeti.RepresentationTheory.GFinite
import Mathlib.Algebra.Ring.Semiconj
import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.Eigenspace.AlgHom
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Kolchin
import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.LinearAlgebra.Eigenspace.JointGenEigenspace

/-!
# Functions on a group with a generalized central character

Let `Z` be a subgroup of a group `G` and let `χ : Z →* kˣ` be a character. A function `f : G → k`
has central character `χ` (`TauCeti.HasCentralCharacter`) when right translation `R(z)` by `z ∈ Z`
multiplies it by `χ z`. It has **generalized central character `χ`** when a power of `R(z) - χ z`
kills it for every `z ∈ Z`.

Not every automorphic form is a sum of functions with a central character. The function `log |x|` on
the ideles is invariant under the rational points, and its translate by `z` is
`log |x| + log |z|`; so it has trivial generalized central character but no central character. For
generalized characters the decomposition does hold over an algebraically closed field `k`: if the
translates of `f` by a central subgroup `Z` span a finite-dimensional space, then `f` is a finite
sum of functions with generalized central characters, and left invariance under a subgroup `Γ`
passes to the summands. The finite-dimensionality holds for automorphic forms on a reductive group,
by `AutomorphicData.isGFinite_centerPointsRightTranslate_of_mem_automorphicForms` in
`TauCeti/NumberTheory/NumberField/Global/AdelicPoints/Automorphic/CentralTranslation.lean`.

## Main definitions

* `TauCeti.HasGeneralizedCentralCharacter Z χ f`: for every `z ∈ Z` a power of `R(z) - χ z` kills
  `f`.
* `TauCeti.generalizedCentralCharacterSubmodule Z χ`: the submodule of these functions.

## Main statements

* `TauCeti.HasGeneralizedCentralCharacter.character_unique_of_nonzero`,
  `TauCeti.iSupIndep_generalizedCentralCharacterSubmodule`: a nonzero function has at most one
  generalized central character, and the spaces for distinct characters are independent.
* `TauCeti.HasGeneralizedCentralCharacter.eq_one_of_leftInvariant`: the character of a nonzero left
  `Γ`-invariant function is trivial on `Γ ∩ Z`, for central `Z`.
* `TauCeti.HasGeneralizedCentralCharacter.exists_hasCentralCharacter`: if the
  translates of a nonzero function with generalized central character `χ` span a finite-dimensional
  space, then this space contains a nonzero function with central character `χ`.
* `TauCeti.HasGeneralizedCentralCharacter.continuous_character`: so if the function is continuous,
  then `χ` is continuous.
* `TauCeti.exists_finsupp_hasGeneralizedCentralCharacter`,
  `TauCeti.exists_finsupp_leftInvariant_hasGeneralizedCentralCharacter`: over an algebraically
  closed field, the decomposition of a function whose translates by `Z` span a finite-dimensional
  space, for `Z` commutative and for `Z` central respectively.
* `TauCeti.hasGeneralizedCentralCharacter_one_of_map_mul_eq_add`,
  `TauCeti.span_range_rightRegular_eq_of_map_mul_eq_add`: the example of an additive character.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

open Module

namespace TauCeti

variable {G k : Type*} [Group G]

section CommRing

variable [CommRing k]

/-- The function `f` on `G` **has generalized central character `χ`** for the subgroup `Z` if, for
every `z ∈ Z`, a power of `R(z) - χ z` kills it, where `(R(z) f)(g) = f (g * z)` is right
translation. The exponent may depend on `z`. The subgroup is not required to be central. -/
def HasGeneralizedCentralCharacter (Z : Subgroup G) (χ : Z →* kˣ) (f : G → k) : Prop :=
  ∀ z : Z, ∃ n : ℕ, ((Representation.rightRegular k G k z - (χ z : k) • 1) ^ n) f = 0

variable {Z : Subgroup G} {χ χ' : Z →* kˣ} {f f' : G → k}

theorem hasGeneralizedCentralCharacter_iff :
    HasGeneralizedCentralCharacter Z χ f ↔
      ∀ z : Z, ∃ n : ℕ, ((Representation.rightRegular k G k z - (χ z : k) • 1) ^ n) f = 0 :=
  Iff.rfl

variable (Z χ) in
/-- The functions on `G` with generalized central character `χ`, as a submodule of all functions. It
is the joint generalized eigenspace of the right translations by `z ∈ Z` for the eigenvalues
`χ z`. -/
def generalizedCentralCharacterSubmodule : Submodule k (G → k) :=
  ⨅ z : Z, End.maxGenEigenspace (Representation.rightRegular k G k z) (χ z)

variable (Z χ) in
/-- The functions with generalized central character `χ` form a joint generalized eigenspace. -/
theorem generalizedCentralCharacterSubmodule_eq_iInf_maxGenEigenspace :
    generalizedCentralCharacterSubmodule Z χ =
      ⨅ z : Z, End.maxGenEigenspace (Representation.rightRegular k G k z) (χ z : k) :=
  (rfl)

@[simp]
theorem mem_generalizedCentralCharacterSubmodule :
    f ∈ generalizedCentralCharacterSubmodule Z χ ↔ HasGeneralizedCentralCharacter Z χ f :=
  End.mem_iInf_maxGenEigenspace_iff (fun z : Z ↦ Representation.rightRegular k G k z) _ f

/-- A central character is a generalized central character, with all exponents `1`. -/
theorem HasCentralCharacter.hasGeneralizedCentralCharacter (hf : HasCentralCharacter Z χ f) :
    HasGeneralizedCentralCharacter Z χ f := fun z ↦ ⟨1, by
  ext g
  simp [hf.apply_mul z g]⟩

namespace HasGeneralizedCentralCharacter

variable (Z χ) in
/-- The zero function has every generalized central character. -/
@[simp]
protected theorem zero : HasGeneralizedCentralCharacter Z χ (0 : G → k) :=
  mem_generalizedCentralCharacterSubmodule.1 (zero_mem _)

protected theorem add (hf : HasGeneralizedCentralCharacter Z χ f)
    (hf' : HasGeneralizedCentralCharacter Z χ f') :
    HasGeneralizedCentralCharacter Z χ (f + f') :=
  mem_generalizedCentralCharacterSubmodule.1 (add_mem (by simpa using hf) (by simpa using hf'))

protected theorem smul (c : k) (hf : HasGeneralizedCentralCharacter Z χ f) :
    HasGeneralizedCentralCharacter Z χ (c • f) :=
  mem_generalizedCentralCharacterSubmodule.1 (Submodule.smul_mem _ c (by simpa using hf))

/-- Generalized central characters multiply under pointwise multiplication of functions. -/
protected theorem mul (hf : HasGeneralizedCentralCharacter Z χ f)
    (hf' : HasGeneralizedCentralCharacter Z χ' f') :
    HasGeneralizedCentralCharacter Z (χ * χ') (f * f') := fun z ↦ by
  -- Right translation by `z` is an algebra endomorphism `T` of the functions on `G`.
  let T := TauCeti.AlgHom.funLeft k (fun _ : G ↦ k) (· * (z : G))
  have hT : T.toLinearMap = Representation.rightRegular k G k z := by
    ext φ g
    rw [AlgHom.toLinearMap_apply, TauCeti.AlgHom.funLeft_apply, Representation.rightRegular_apply]
  have h := T.mul_mem_maxGenEigenspace (a := χ z) (b := χ' z) (x := f) (y := f')
  rw [hT] at h
  exact (End.mem_maxGenEigenspace _ _ _).1 <|
    h ((End.mem_maxGenEigenspace _ _ _).2 (hf z)) ((End.mem_maxGenEigenspace _ _ _).2 (hf' z))

/-- A generalized central character for `Z` restricts to one for a smaller subgroup. -/
theorem mono {Z' : Subgroup G} (h : Z' ≤ Z) (hf : HasGeneralizedCentralCharacter Z χ f) :
    HasGeneralizedCentralCharacter Z' (χ.comp (Subgroup.inclusion h)) f :=
  fun z ↦ hf (Subgroup.inclusion h z)

/-- A linear map commuting with the right translations by `Z` keeps the generalized central
character. -/
theorem map_of_commute (hf : HasGeneralizedCentralCharacter Z χ f) {T : End k (G → k)}
    (hT : ∀ z : Z, Commute (Representation.rightRegular k G k z) T) :
    HasGeneralizedCentralCharacter Z χ (T f) :=
  mem_generalizedCentralCharacterSubmodule.1 <| End.mapsTo_iInf_genEigenspace_of_comm hT
    (fun z ↦ (χ z : k)) ⊤ (mem_generalizedCentralCharacterSubmodule.2 hf)

/-- Left translation keeps the generalized central character, for any subgroup `Z`. -/
theorem leftTranslate (hf : HasGeneralizedCentralCharacter Z χ f) (x : G) :
    HasGeneralizedCentralCharacter Z χ fun g ↦ f (x * g) :=
  hf.map_of_commute (T := LinearMap.funLeft k k (x * ·)) fun z ↦
    LinearMap.ext fun φ ↦ funext fun g ↦ by simp [mul_assoc]

/-- Right translation by an element that commutes with `Z` keeps the generalized central
character. -/
theorem rightTranslate_of_mem_centralizer (hf : HasGeneralizedCentralCharacter Z χ f) {y : G}
    (hy : y ∈ Subgroup.centralizer (Z : Set G)) :
    HasGeneralizedCentralCharacter Z χ fun g ↦ f (g * y) := by
  have := hf.map_of_commute (T := Representation.rightRegular k G k y) fun z ↦
    (show Commute (z : G) y from Subgroup.mem_centralizer_iff.1 hy z z.property).map _
  rwa [show Representation.rightRegular k G k y f = fun g ↦ f (g * y) from
    funext (Representation.rightRegular_apply y f)] at this

/-- Right translation by an element of `Z` keeps the generalized central character, for any subgroup
`Z`. -/
theorem rightRegular (hf : HasGeneralizedCentralCharacter Z χ f) (z : Z) :
    HasGeneralizedCentralCharacter Z χ (Representation.rightRegular k G k z f) := fun w ↦ by
  obtain ⟨n, hn⟩ := hf (z⁻¹ * w * z)
  have hχ : χ (z⁻¹ * w * z) = χ w := by
    rw [map_mul, map_mul, mul_right_comm, map_inv, inv_mul_cancel, one_mul]
  have h : SemiconjBy (Representation.rightRegular k G k z)
      (Representation.rightRegular k G k (z⁻¹ * w * z : Z) - (χ w : k) • 1)
      (Representation.rightRegular k G k w - (χ w : k) • 1) := by
    refine .sub_right ?_ (.smul_right (.one_right _) _)
    rw [SemiconjBy, ← map_mul, ← map_mul]
    simp [mul_assoc]
  refine ⟨n, ?_⟩
  rw [← mul_apply_eq_comp, ← (h.pow_right n).eq, mul_apply_eq_comp, ← hχ, hn, map_zero]

/-- If `Z` is central, then right translation by every element keeps the generalized central
character. -/
theorem rightTranslate (hf : HasGeneralizedCentralCharacter Z χ f) (hZ : Z ≤ Subgroup.center G)
    (y : G) : HasGeneralizedCentralCharacter Z χ fun g ↦ f (g * y) :=
  hf.rightTranslate_of_mem_centralizer <|
    Subgroup.mem_centralizer_iff.2 fun _ hz ↦ (Subgroup.mem_center_iff.1 (hZ hz) y).symm

end HasGeneralizedCentralCharacter

/-- An additive character `ℓ` of `G`, such as `log |·|` on the ideles, has trivial generalized
central character: `R(z) - 1` maps it to the constant `ℓ z`, which `R(z) - 1` kills. If `ℓ` is
nonzero on `Z`, it has no central character, by
`TauCeti.not_hasCentralCharacter_of_map_mul_eq_add`. -/
theorem hasGeneralizedCentralCharacter_one_of_map_mul_eq_add (Z : Subgroup G) {ℓ : G → k}
    (hℓ : ∀ g h, ℓ (g * h) = ℓ g + ℓ h) : HasGeneralizedCentralCharacter Z 1 ℓ := fun z ↦ ⟨2, by
  ext g
  simp [pow_two, hℓ]⟩

end CommRing

section NoZeroDivisors

variable [CommRing k] [NoZeroDivisors k] {Z : Subgroup G} {χ χ' : Z →* kˣ} {f : G → k}

/-- A nonzero function has at most one generalized central character. -/
theorem HasGeneralizedCentralCharacter.character_unique_of_nonzero
    (hf : HasGeneralizedCentralCharacter Z χ f) (hf' : HasGeneralizedCentralCharacter Z χ' f)
    (h0 : f ≠ 0) : χ = χ' := by
  have : Nontrivial k := by
    by_contra! h
    exact h0 (Subsingleton.elim _ _)
  have := NoZeroDivisors.to_isDomain k
  ext z
  by_contra h
  exact h0 <| Submodule.disjoint_def.1 (End.disjoint_genEigenspace _ h ⊤ ⊤) f
    ((End.mem_maxGenEigenspace _ _ _).2 (hf z)) ((End.mem_maxGenEigenspace _ _ _).2 (hf' z))

/-- If `Z` is central, then the generalized central character of a nonzero function invariant under
left translation by `Γ` is trivial on `Γ ∩ Z`. -/
theorem HasGeneralizedCentralCharacter.eq_one_of_leftInvariant {Γ : Subgroup G}
    (hf : HasGeneralizedCentralCharacter Z χ f) (hZ : Z ≤ Subgroup.center G)
    (hΓ : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (h0 : f ≠ 0) {z : Z} (hz : (z : G) ∈ Γ) : χ z = 1 := by
  -- On `Γ ∩ Z` the function has the trivial central character.
  have h1 : HasCentralCharacter (Γ ⊓ Z) 1 f := hasCentralCharacter_one_iff.2 fun z g ↦ by
    rw [Subgroup.mem_center_iff.1 (hZ z.property.2) g, hΓ z z.property.1 g]
  exact DFunLike.congr_fun ((hf.mono inf_le_right).character_unique_of_nonzero
    h1.hasGeneralizedCentralCharacter h0) (⟨z, hz, z.property⟩ : (Γ ⊓ Z : Subgroup G))

/-- **Independence of generalized central characters**: the spaces of functions with generalized
central character `χ`, for `χ` running over the characters of `Z`, are independent. -/
theorem iSupIndep_generalizedCentralCharacterSubmodule (Z : Subgroup G) :
    iSupIndep fun χ : Z →* kˣ ↦ generalizedCentralCharacterSubmodule Z χ := by
  cases subsingleton_or_nontrivial k
  · exact fun _ ↦ disjoint_of_subsingleton
  have := NoZeroDivisors.to_isDomain k
  simp only [generalizedCentralCharacterSubmodule_eq_iInf_maxGenEigenspace]
  exact (iSupIndep.iInf _ fun z : Z ↦
    End.independent_maxGenEigenspace (Representation.rightRegular k G k z)).comp
      (f := fun (χ : Z →* kˣ) z ↦ (χ z : k)) fun _ _ h ↦
        MonoidHom.ext fun z ↦ Units.ext (congrFun h z)

end NoZeroDivisors

section Field

variable [Field k] {Z : Subgroup G} {f : G → k}

/-- Let `Z` be commutative and `k` algebraically closed. A space `p` of functions that is stable
under right translation by `Z`, and in which the translates of each function span a
finite-dimensional space, is the sum of its subspaces of functions with a generalized central
character. The sum is direct by `TauCeti.iSupIndep_generalizedCentralCharacterSubmodule`. -/
theorem iSup_inf_generalizedCentralCharacterSubmodule_eq [IsAlgClosed k] [IsMulCommutative Z]
    {p : Submodule k (G → k)}
    (hp : ∀ z : Z, ∀ f ∈ p, Representation.rightRegular k G k z f ∈ p)
    (hfin : ∀ f ∈ p,
      Representation.IsGFinite ((Representation.rightRegular k G k).comp Z.subtype) f) :
    ⨆ χ : Z →* kˣ, p ⊓ generalizedCentralCharacterSubmodule Z χ = p := by
  have h := Representation.iSup_inf_iInf_maxGenEigenspace_eq_of_isGFinite
    (ρ := (Representation.rightRegular k G k).comp Z.subtype)
    (fun z z' ↦ (show Commute z z' from mul_comm' z z').map _) hp hfin
    fun z φ hφ ↦ (hfin φ hφ).mem_iSup_maxGenEigenspace z
  rw [← (MonoidHom.toHomUnitsMulEquiv (G := Z) (M := k)).symm.toEquiv.iSup_comp] at h
  simpa only [generalizedCentralCharacterSubmodule_eq_iInf_maxGenEigenspace,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MonoidHom.toHomUnitsMulEquiv_symm_apply,
    MonoidHom.comp_apply, Units.coeHom_apply, Subgroup.subtype_apply] using h

/-- **Decomposition of a function by generalized central characters.** Let `Z` be commutative and
`k` algebraically closed. If the right translates of `f` by `Z` span a finite-dimensional space,
then `f` is a finite sum of functions in that space, each with a generalized central character. -/
theorem exists_finsupp_hasGeneralizedCentralCharacter [IsAlgClosed k] [IsMulCommutative Z]
    (hf : Representation.IsGFinite ((Representation.rightRegular k G k).comp Z.subtype) f) :
    ∃ F : (Z →* kˣ) →₀ (G → k), (∀ χ, HasGeneralizedCentralCharacter Z χ (F χ) ∧
      F χ ∈ Submodule.span k (Set.range fun z : Z ↦ Representation.rightRegular k G k z f)) ∧
      F.sum (fun _ φ ↦ φ) = f := by
  let ρ : Representation k Z (G → k) := (Representation.rightRegular k G k).comp Z.subtype
  let W := ρ.cyclicSubrepresentation f
  have hW : W.toSubmodule = Submodule.span k (Set.range fun z : Z ↦
    Representation.rightRegular k G k z f) := ρ.toSubmodule_cyclicSubrepresentation f
  have : FiniteDimensional k W.toSubmodule := hW ▸ (ρ.isGFinite_iff f).1 hf
  have h := iSup_inf_generalizedCentralCharacterSubmodule_eq (p := W.toSubmodule)
    (fun z φ hφ ↦ W.apply_mem_toSubmodule z hφ) fun φ hφ ↦
      Representation.IsGFinite.of_mem W.apply_mem_toSubmodule hφ
  obtain ⟨F, hF, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ f).1
    (h.ge (ρ.mem_cyclicSubrepresentation_self f))
  exact ⟨F, fun χ ↦ ⟨mem_generalizedCentralCharacterSubmodule.1 (hF χ).2, hW ▸ (hF χ).1⟩, hs⟩

/-- **Joint eigenvectors.** Let `f` be a nonzero function with generalized central character `χ`
whose translates by `Z` span a finite-dimensional space. Then this space contains a nonzero function
with central character `χ`. The group `Z` need not be commutative. -/
theorem HasGeneralizedCentralCharacter.exists_hasCentralCharacter
    {χ : Z →* kˣ} (hf : HasGeneralizedCentralCharacter Z χ f) (h0 : f ≠ 0)
    (hfin : Representation.IsGFinite ((Representation.rightRegular k G k).comp Z.subtype) f) :
    ∃ φ ∈ Submodule.span k (Set.range fun z : Z ↦ Representation.rightRegular k G k z f),
      φ ≠ 0 ∧ HasCentralCharacter Z χ φ := by
  let ρ : Representation k Z (G → k) := (Representation.rightRegular k G k).comp Z.subtype
  let W := ρ.cyclicSubrepresentation f
  have hW : W.toSubmodule = Submodule.span k (Set.range fun z : Z ↦
    Representation.rightRegular k G k z f) := ρ.toSubmodule_cyclicSubrepresentation f
  have : FiniteDimensional k W.toSubmodule := hW ▸ (ρ.isGFinite_iff f).1 hfin
  have : Nontrivial W.toSubmodule :=
    ⟨⟨f, ρ.mem_cyclicSubrepresentation_self f⟩, 0, fun h ↦ h0 (congrArg Subtype.val h)⟩
  -- Every function in `W` has generalized central character `χ`.
  have hle : W.toSubmodule ≤ generalizedCentralCharacterSubmodule Z χ := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    exact mem_generalizedCentralCharacterSubmodule.2 (hf.rightRegular z)
  -- Twisting `W` by `χ⁻¹` gives a unipotent representation, which has a fixed vector
  -- by Kolchin's theorem.
  obtain ⟨v, hv, hσv⟩ := (Representation.charTwist χ⁻¹ W.toRepresentation
    ).exists_common_fixed_vector_of_isUnipotent fun z ↦ by
      refine Module.End.isNilpotent_iff_of_finite.2 fun v ↦ ?_
      obtain ⟨n, hn⟩ := mem_generalizedCentralCharacterSubmodule.1 (hle v.property) z
      let S := ρ z - (χ z : k) • 1
      have hS : ∀ w ∈ W.toSubmodule, S w ∈ W.toSubmodule := fun w hw ↦
        sub_mem (W.apply_mem_toSubmodule z hw) (W.toSubmodule.smul_mem _ hw)
      have h : Representation.charTwist χ⁻¹ W.toRepresentation z - 1 =
          ((χ z)⁻¹ : kˣ) • S.restrict hS := by
        ext w g
        simp [S, Units.smul_def, mul_sub]
      refine ⟨n, ?_⟩
      have hv : (S ^ n).restrict (Module.End.pow_apply_mem_of_forall_mem n hS) v = 0 :=
        Subtype.ext ((LinearMap.coe_restrict_apply _ _).trans hn)
      rw [h, smul_pow, Module.End.pow_restrict, LinearMap.smul_apply, hv, smul_zero]
  refine ⟨v, hW ▸ v.property, by simpa using hv, hasCentralCharacter_iff.2 fun z g ↦ ?_⟩
  have h := congrArg (fun w : W.toSubmodule ↦ (χ z : k) * w.val g) (hσv z)
  simpa [ρ, Units.smul_def] using h

/-- **Continuity of a generalized central character.** Let `f` be a nonzero continuous function with
generalized central character `χ` whose translates by `Z` span a finite-dimensional space. Then `χ`
is continuous. -/
theorem HasGeneralizedCentralCharacter.continuous_character [TopologicalSpace G]
    [SeparatelyContinuousMul G] [TopologicalSpace k] [IsTopologicalDivisionRing k]
    {χ : Z →* kˣ} (hf : HasGeneralizedCentralCharacter Z χ f) (h0 : f ≠ 0)
    (hfin : Representation.IsGFinite ((Representation.rightRegular k G k).comp Z.subtype) f)
    (hcont : Continuous f) : Continuous χ := by
  obtain ⟨φ, hφ, hφ0, hφχ⟩ := hf.exists_hasCentralCharacter h0 hfin
  have hφc : Continuous φ := by
    clear hφ0 hφχ
    induction hφ using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨z, rfl⟩ := h
      exact (hcont.comp (continuous_mul_const (z : G))).congr fun g ↦
        (Representation.rightRegular_apply (z : G) f g).symm
    | zero => exact continuous_zero
    | add _ _ _ _ h h' => exact h.add h'
    | smul c _ _ h => exact h.const_smul c
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hφ0
  refine Units.isEmbedding_val₀.continuous_iff.2 ?_
  have h : Continuous fun z : Z ↦ φ (g * z) * (φ g)⁻¹ :=
    (hφc.comp ((continuous_const_mul g).comp continuous_subtypeVal)).mul_const _
  convert h using 2 with z
  rw [hφχ.apply_mul z g, mul_inv_cancel_right₀ hg, Function.comp_apply]

/-- **Decomposition of a left invariant function by generalized central characters.** Let `Z` be
central, `k` algebraically closed and `f` invariant under left translation by `Γ`. If the right
translates of `f` by `Z` span a finite-dimensional space, then `f` is a finite sum of left
`Γ`-invariant functions with generalized central characters, and the characters that occur are
trivial on `Γ ∩ Z`. -/
theorem exists_finsupp_leftInvariant_hasGeneralizedCentralCharacter [IsAlgClosed k]
    {Γ : Subgroup G} (hZ : Z ≤ Subgroup.center G) (hΓ : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (hf : Representation.IsGFinite ((Representation.rightRegular k G k).comp Z.subtype) f) :
    ∃ F : (Z →* kˣ) →₀ (G → k), (∀ χ, HasGeneralizedCentralCharacter Z χ (F χ) ∧
      ∀ γ ∈ Γ, ∀ g, F χ (γ * g) = F χ g) ∧
      (∀ χ ∈ F.support, ∀ z : Z, (z : G) ∈ Γ → χ z = 1) ∧ F.sum (fun _ φ ↦ φ) = f := by
  have : IsMulCommutative Z := isMulCommutative_anti hZ
  obtain ⟨F, hF, hs⟩ := exists_finsupp_hasGeneralizedCentralCharacter hf
  -- Left translation by `γ` and the identity agree on the translates of `f`, so on their span.
  have hinv (χ : Z →* kˣ) (γ : G) (hγ : γ ∈ Γ) (g : G) : F χ (γ * g) = F χ g := by
    refine congrFun (LinearMap.eqOn_span (f := LinearMap.funLeft k k (γ * ·)) (g := .id) ?_
      (hF χ).2) g
    rintro _ ⟨z, rfl⟩
    ext g
    simp [LinearMap.funLeft_apply, mul_assoc, hΓ γ hγ]
  exact ⟨F, fun χ ↦ ⟨(hF χ).1, hinv χ⟩, fun χ hχ z hz ↦
    (hF χ).1.eq_one_of_leftInvariant hZ (hinv χ) (Finsupp.mem_support_iff.1 hχ) hz, hs⟩

/-- For an additive character `ℓ` of `G` that is nonzero on `Z`, such as `log |·|` on the ideles,
the right translates by `Z` span the plane of `ℓ` and the constant function `1`. -/
theorem span_range_rightRegular_eq_of_map_mul_eq_add {ℓ : G → k}
    (hℓ : ∀ g h, ℓ (g * h) = ℓ g + ℓ h) {z : Z} (hz : ℓ z ≠ 0) :
    Submodule.span k (Set.range fun z : Z ↦ Representation.rightRegular k G k z ℓ) =
      Submodule.span k {ℓ, 1} := by
  have h (y : G) : Representation.rightRegular k G k y ℓ = ℓ + ℓ y • (1 : G → k) := by
    ext g
    simp [hℓ]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, rfl⟩
    exact Submodule.mem_span_pair.2 ⟨1, ℓ y, by rw [one_smul]; exact (h y).symm⟩
  · set S := Submodule.span k (Set.range fun z : Z ↦ Representation.rightRegular k G k z ℓ)
    have hS (y : Z) : Representation.rightRegular k G k y ℓ ∈ S := Submodule.subset_span ⟨y, rfl⟩
    have h1 : ℓ ∈ S := by
      simpa only [OneMemClass.coe_one, map_one, one_apply_eq_self] using hS 1
    have h2 : (1 : G → k) = (ℓ z)⁻¹ • (Representation.rightRegular k G k z ℓ - ℓ) := by
      rw [h z, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hz, one_smul]
    refine Set.insert_subset h1 (Set.singleton_subset_iff.2 ?_)
    rw [h2]
    exact Submodule.smul_mem _ _ (sub_mem (hS z) h1)

end Field

end TauCeti
