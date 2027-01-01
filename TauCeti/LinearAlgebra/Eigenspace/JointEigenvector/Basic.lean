/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Invariant
import TauCeti.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.End.Adjoin

/-!
# Joint eigenvectors of commuting semisimple families

The eigenvalue function of a joint eigenvector of a monoid-hom representation
`ρ : G →* Module.End K V` is a character: it maps `1` to `1`, is multiplicative, and, for
a group, valued in units, assembling into `MonoidHom.unitHomOfJointEigenvector : G →* Kˣ`.
For an algebra representation it is moreover additive and `R`-linear, assembling into
`AlgHom.eigenvalueHomOfJointEigenvector : A →ₐ[R] K`. This much
needs no division — a nonzero vector cancels over a commutative ring without zero divisors
acting torsion-freely, and on a group multiplicativity exhibits the inverse of `χ g` as
`χ g⁻¹`. This yields the simultaneous-diagonalization toolkit for a commuting family of
semisimple endomorphisms: the joint eigenspaces are supremum-independent, they span in finite
dimension when every member is diagonalizable (as a semisimple endomorphism is over an
algebraically closed field), and every invariant submodule is the supremum of its intersections
with them.

When `G` is a *finite commutative group* there is a second, unconditional route to the same
spanning statements. Averaging against the characters of `G` produces Fourier projectors onto
the joint eigenspaces, so they exhaust the whole space — and cut out every invariant submodule —
with no algebraic-closedness, finite-dimensionality or semisimplicity hypothesis; all that is
needed is enough roots of unity in `K` and `Nat.card G` invertible there.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/HeckeRIngs/GL2/CharacterDecomp.lean`, Chris Birkbeck,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>), extracted as
representation-theoretic infrastructure with no modular-forms dependence: there `G` is the
group `(ZMod N)ˣ` of diamond operators, and the character eigenspaces are the nebentypus
components of `M_k(Γ₁(N))`.

## Main results

* `Module.End.mapsTo_iInf_genEigenspace_of_comm`,
  `Module.End.mapsTo_inf_iInf_maxGenEigenspace_of_comm_restrict`: an operator commuting with a
  family preserves its common generalized eigenspaces, and their parts in a common invariant
  submodule if it commutes with the family only there.
* `Module.End.exists_mem_iInf_maxGenEigenspace_apply_ne_zero`: over an algebraically closed field,
  a non-zero linear form is non-zero on some common generalized eigenspace of a commuting family.
* `Module.End.exists_finite_joint_weights` gives a finite set of joint weights with nonzero
  joint eigenspaces. They cover all eigenvalues of each member of a commuting diagonalizable family.
* `MonoidHom.unitHomOfJointEigenvector`: the eigenvalue function of a nonzero joint eigenvector of a
  group representation, as a monoid homomorphism `G →* Kˣ`.
* `AlgHom.eigenvalueHomOfJointEigenvector`: the eigenvalue function of a nonzero joint
  eigenvector of an algebra representation, as an algebra homomorphism `A →ₐ[R] K`.
* `AlgHom.exists_forall_apply_eq_smul_of_adjoin_eq_top`: an algebra acts through a character on
  every nonzero joint eigenvector of a generating set.
* `iSupIndep_iInf_eigenspace`,
  `iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top`,
  `iSup_iInf_eigenspace_eq_top_of_isSemisimple`,
  `iSup_inf_iInf_eigenspace_of_invariant`: joint eigenspaces of a commuting family are
  independent (with no further hypotheses), exhaust the space when each member is diagonalizable
  (over any field) or semisimple (over an algebraically closed field), and decompose every
  invariant submodule — with the character-indexed forms (`…_unitHom…`) for group
  representations.
* `Submodule.mem_of_sum_mem_iInf_eigenspace`: over a field, a submodule invariant under any
  family of endomorphisms contains the components of each of its elements that is a sum of joint
  eigenvectors for pairwise distinct eigenvalue functions.
* `Submodule.inf_iSup_iInf_eigenspace`: consequently such a submodule meets a sum of joint
  eigenspaces in the sum of its intersections with them; here no commutation, finiteness or
  distinctness of the eigenvalue functions is assumed.
* `Submodule.inf_iSup_eigenspace_algebraMap`: the same for one endomorphism over a commutative ring
  and eigenvalues in a field contained in it. Hence, if such a submodule lies in the sum of these
  eigenspaces, it is contained in every submodule that contains its eigenvectors for these
  eigenvalues (`Submodule.le_of_forall_mem_eigenspace_algebraMap`).
* `Module.End.iSup_eigenspace_restrict_eq_top`: if the eigenspaces of an endomorphism for a family
  of eigenvalues span the space, then those of its restriction to an invariant submodule span the
  submodule.
* `iInf_eigenspace_eq_of_iSup_eq_top`, `iInf_eigenspace_eq_bot_of_iSup_eq_top`: if spanning
  summands carry pairwise distinct joint scalars of any family of endomorphisms, every summand is
  a joint eigenspace, and every other joint eigenspace is zero.
* `MonoidHom.finite_nonzeroJointWeights`, `MonoidHom.natCard_nonzeroJointWeights_le_finrank`:
  a representation on a finite module over a domain has finitely many nonzero joint weights,
  with their number bounded by its rank.
* `iSup_iInf_eigenspace_unitHom_eq_top_of_commGroup`,
  `iSup_inf_iInf_eigenspace_unitHom_of_invariant_of_commGroup`: for a finite commutative `G`
  with `[HasEnoughRootsOfUnity K (Monoid.exponent G)]` and `IsUnit (Nat.card G : K)`, the
  character eigenspaces span the whole space, and every invariant submodule is the supremum of
  its intersections with them — proved by finite-group Fourier projectors, so neither
  semisimplicity nor finite dimension is assumed.
* `TauCeti.exists_algHom_adjoin_apply_eq_of_baseChange_apply_eq_smul`: a nonzero common
  eigenvector of the base changes `(T i).baseChange k` to a field `k` defines a character of the
  `O`-subalgebra generated by the `T i`, with value `a i` at `T i`.
-/

public section

noncomputable section

namespace TauCeti

variable {G K V : Type*} [AddCommGroup V]

/-! ### The restriction bridge -/

section BridgeScalars

variable [CommRing K] [Module K V]

/-- **The restriction bridge for joint eigenspaces**: for a family of endomorphisms mapping a
submodule `p` into itself, the part of a joint eigenspace lying in `p` is the image of the
joint eigenspace of the restricted family. This is the eigenspace analogue of
`Submodule.inf_iInf_maxGenEigenspace_of_forall_mapsTo`. -/
theorem _root_.Submodule.inf_iInf_eigenspace_of_forall_mapsTo {ι : Type*}
    {f : ι → Module.End K V} (p : Submodule K V) (hp : ∀ i, Set.MapsTo (f i) p p)
    (χ : ι → K) :
    p ⊓ ⨅ i, (f i).eigenspace (χ i) =
      (⨅ i, Module.End.eigenspace ((f i).restrict (hp i)) (χ i)).map p.subtype := by
  cases isEmpty_or_nonempty ι
  · simp [iInf_of_isEmpty]
  · simp_rw [Module.End.eigenspace, inf_iInf, p.inf_genEigenspace _ (hp _),
      Submodule.map_iInf _ p.injective_subtype]

/-- An operator commuting with a family preserves each common generalized eigenspace, of any
order `k`; `k = 1` gives the common eigenspaces and `k = ⊤` the common maximal generalized
eigenspaces. -/
theorem _root_.Module.End.mapsTo_iInf_genEigenspace_of_comm {τ : Type*}
    {f : τ → Module.End K V} {g : Module.End K V}
    (hc : ∀ i, Commute (f i) g) (χ : τ → K) (k : ℕ∞) :
    Set.MapsTo g (⨅ i, (f i).genEigenspace (χ i) k : Submodule K V)
      (⨅ i, (f i).genEigenspace (χ i) k : Submodule K V) := fun _ hv ↦
  (Submodule.mem_iInf _).mpr fun i ↦
    Module.End.mapsTo_genEigenspace_of_comm (hc i) (χ i) k ((Submodule.mem_iInf _).mp hv i)

/-- An operator commuting with a family preserves each common eigenspace. -/
theorem _root_.Module.End.mapsTo_iInf_eigenspace_of_comm {τ : Type*}
    {f : τ → Module.End K V} {g : Module.End K V}
    (hc : ∀ i, Commute (f i) g) (χ : τ → K) :
    Set.MapsTo g (⨅ i, (f i).eigenspace (χ i) : Submodule K V)
      (⨅ i, (f i).eigenspace (χ i) : Submodule K V) :=
  Module.End.mapsTo_iInf_genEigenspace_of_comm hc χ 1

/-- Let the operators `f i` and `g` preserve a submodule `p`, and let the restriction of `g` to `p`
commute with those of the `f i`. Then `g` preserves the part in `p` of each common maximal
generalized eigenspace of the `f i`, although `g` need not commute with the `f i` outside `p`. -/
theorem _root_.Module.End.mapsTo_inf_iInf_maxGenEigenspace_of_comm_restrict {τ : Type*}
    {f : τ → Module.End K V} {g : Module.End K V} {p : Submodule K V}
    (hf : ∀ i, ∀ x ∈ p, f i x ∈ p) (hg : ∀ x ∈ p, g x ∈ p)
    (hc : ∀ i, Commute ((f i).restrict (hf i)) (g.restrict hg)) (χ : τ → K) :
    Set.MapsTo g (p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i) : Submodule K V)
      (p ⊓ ⨅ i, (f i).maxGenEigenspace (χ i) : Submodule K V) := by
  -- The space is the image in `V` of the common eigenspace of the restrictions to `p`.
  rw [Submodule.inf_iInf_maxGenEigenspace_of_forall_mapsTo f p hf]
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨g.restrict hg u, Module.End.mapsTo_iInf_genEigenspace_of_comm hc χ ⊤ hu, rfl⟩

end BridgeScalars

/-! ### Eigenvalues of a joint eigenvector

Group actions have nonzero joint eigenvalues over any commutative ring. Over a commutative
ring with cancellation acting torsion-freely, a nonzero vector cancels, so the eigenvalue
function also assembles into a homomorphism.
-/

section GroupScalars

variable [CommRing K] [Module K V] [Group G]

/-- The eigenvalues of a nonzero joint eigenvector of a group representation are nonzero,
since each group element acts injectively. No cancellation or torsion-freeness is needed. -/
lemma _root_.MonoidHom.eigenvalue_ne_zero_of_jointEigenvector
    (ρ : G →* Module.End K V) (χ : G → K) (v : V)
    (hv : v ≠ 0) (hv_mem : ∀ g, v ∈ (ρ g).eigenspace (χ g)) (g : G) :
    χ g ≠ 0 := by
  intro hχ
  apply hv
  apply ((Module.End.isUnit_iff _).mp ((Group.isUnit g).map ρ)).injective
  simpa [hχ] using Module.End.mem_eigenspace_iff.mp (hv_mem g)

end GroupScalars

section CancelScalars

variable [CommRing K] [IsCancelMulZero K] [Module K V] [Module.IsTorsionFree K V]

section MulOne

variable [MulOne G]

/-- If `v ≠ 0` is a joint eigenvector of a monoid-hom representation
`ρ : G →* Module.End K V` with eigenvalues `χ g`, then the eigenvalue at the
identity is `1`. -/
lemma _root_.MonoidHom.eigenvalue_one_of_jointEigenvector (ρ : G →* Module.End K V) (χ : G → K)
    (v : V) (hv : v ≠ 0) (hv_mem : ∀ g, v ∈ (ρ g).eigenspace (χ g)) : χ 1 = 1 := by
  have h1 := hv_mem 1
  rw [Module.End.mem_eigenspace_iff, map_one, one_apply_eq_self] at h1
  exact (smul_left_inj hv).mp (by rw [← h1, one_smul])

/-- If `v ≠ 0` is a joint eigenvector of a monoid-hom representation
`ρ : G →* Module.End K V` with eigenvalues `χ g`, then the eigenvalues are
multiplicative: `χ (g₁ * g₂) = χ g₁ * χ g₂`. -/
lemma _root_.MonoidHom.eigenvalue_mul_of_jointEigenvector (ρ : G →* Module.End K V) (χ : G → K)
    (v : V) (hv : v ≠ 0) (hv_mem : ∀ g, v ∈ (ρ g).eigenspace (χ g)) (g₁ g₂ : G) :
    χ (g₁ * g₂) = χ g₁ * χ g₂ := by
  have h := hv_mem (g₁ * g₂)
  rw [Module.End.mem_eigenspace_iff, map_mul] at h
  refine (smul_left_inj hv).mp ?_
  rw [← h, mul_apply_eq_comp, Module.End.mem_eigenspace_iff.mp (hv_mem g₂), map_smul,
    Module.End.mem_eigenspace_iff.mp (hv_mem g₁), smul_smul, mul_comm (χ g₂) (χ g₁)]

end MulOne

section Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Algebra R K] [Module R V]
  [IsScalarTower R K V]

/-- Given a joint eigenvector `v ≠ 0` for an algebra representation
`ρ : A →ₐ[R] Module.End K V`, the eigenvalue function `χ : A → K` is an `R`-algebra
homomorphism. -/
def _root_.AlgHom.eigenvalueHomOfJointEigenvector (ρ : A →ₐ[R] Module.End K V) (χ : A → K)
    (v : V) (hv : v ≠ 0) (hv_mem : ∀ a, v ∈ (ρ a).eigenspace (χ a)) : A →ₐ[R] K where
  toFun := χ
  map_one' := ρ.toMonoidHom.eigenvalue_one_of_jointEigenvector χ v hv hv_mem
  map_mul' := ρ.toMonoidHom.eigenvalue_mul_of_jointEigenvector χ v hv hv_mem
  map_zero' := (smul_left_inj hv).mp <| by
    rw [← Module.End.mem_eigenspace_iff.mp (hv_mem 0), map_zero, zero_smul, LinearMap.zero_apply]
  map_add' a b := (smul_left_inj hv).mp <| by
    rw [← Module.End.mem_eigenspace_iff.mp (hv_mem (a + b)), add_smul,
      ← Module.End.mem_eigenspace_iff.mp (hv_mem a), ← Module.End.mem_eigenspace_iff.mp (hv_mem b),
      map_add, LinearMap.add_apply]
  commutes' r := (smul_left_inj hv).mp <| by
    rw [← Module.End.mem_eigenspace_iff.mp (hv_mem _), AlgHom.commutes,
      Module.algebraMap_end_apply, algebraMap_smul]

@[simp]
lemma _root_.AlgHom.eigenvalueHomOfJointEigenvector_apply (ρ : A →ₐ[R] Module.End K V)
    (χ : A → K) (v : V) (hv : v ≠ 0) (hv_mem : ∀ a, v ∈ (ρ a).eigenspace (χ a)) (a : A) :
    ρ.eigenvalueHomOfJointEigenvector χ v hv hv_mem a = χ a := (rfl)

/-- **A joint eigenvector of a generating set defines a character.** Let `A` be generated by `s` as
an `R`-algebra, and let `ρ : A →ₐ[R] Module.End K V` be a representation. If a nonzero vector `v` is
an eigenvector of the operators `ρ a` for `a ∈ s`, then `A` acts on `v` through a character
`A →ₐ[R] K`, namely `AlgHom.eigenvalueHomOfJointEigenvector`. No commutativity of `A` is assumed. -/
theorem _root_.AlgHom.exists_forall_apply_eq_smul_of_adjoin_eq_top (ρ : A →ₐ[R] Module.End K V)
    {s : Set A} (hs : Algebra.adjoin R s = ⊤) {v : V} (hv : v ≠ 0)
    (h : ∀ a ∈ s, ρ a v ∈ Submodule.span K {v}) : ∃ χ : A →ₐ[R] K, ∀ a, ρ a v = χ a • v := by
  have key (a : A) : ∃ c : K, ρ a v = c • v := by
    refine exists_smul_eq_of_mem_adjoin (R := R) (s := ρ '' s)
      (Set.forall_mem_image.2 fun a ha ↦ ?_) ?_
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h a ha)
      exact ⟨c, hc.symm⟩
    · rw [← AlgHom.map_adjoin, hs]
      exact Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩
  choose χ hχ using key
  exact ⟨ρ.eigenvalueHomOfJointEigenvector χ v hv fun a ↦ Module.End.mem_eigenspace_iff.2 (hχ a),
    by simpa using hχ⟩

end Algebra

section Group

variable [Group G]

/-- Given a joint eigenvector `v ≠ 0` for a monoid-hom representation
`ρ : G →* Module.End K V` of a group `G`, the eigenvalue function `χ : G → K`
factors through a monoid homomorphism `G →* Kˣ`. -/
def _root_.MonoidHom.unitHomOfJointEigenvector (ρ : G →* Module.End K V) (χ : G → K) (v : V)
    (hv : v ≠ 0) (hv_mem : ∀ g, v ∈ (ρ g).eigenspace (χ g)) : G →* Kˣ :=
  MonoidHom.toHomUnits
    { toFun := χ
      map_one' := ρ.eigenvalue_one_of_jointEigenvector χ v hv hv_mem
      map_mul' := ρ.eigenvalue_mul_of_jointEigenvector χ v hv hv_mem }

@[simp]
lemma _root_.MonoidHom.unitHomOfJointEigenvector_apply (ρ : G →* Module.End K V) (χ : G → K)
    (v : V) (hv : v ≠ 0) (hv_mem : ∀ g, v ∈ (ρ g).eigenspace (χ g)) (g : G) :
    ((ρ.unitHomOfJointEigenvector χ v hv hv_mem g) : K) = χ g := (rfl)

/-- If the joint eigenspace of an eigenvalue function `χ` of a group representation is
nonzero, then `χ` is (the underlying function of) a character `G →* Kˣ`. -/
lemma exists_unitHom_of_iInf_eigenspace_ne_bot {ρ : G →* Module.End K V}
    {χ : G → K} (hχ : ⨅ g, (ρ g).eigenspace (χ g) ≠ ⊥) :
    ∃ χ₀ : G →* Kˣ, (fun g ↦ ((χ₀ g) : K)) = χ := by
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hχ
  exact ⟨ρ.unitHomOfJointEigenvector χ v hv_ne ((Submodule.mem_iInf _).mp hv_mem), rfl⟩

/-- A family of submodules lying in the joint eigenspaces of a group representation has the
same supremum over the characters `G →* Kˣ` as over all eigenvalue functions `G → K`. -/
private lemma iSup_unitHom_eq_iSup {ρ : G →* Module.End K V}
    (F : (G → K) → Submodule K V) (hF : ∀ χ, F χ ≤ ⨅ g, (ρ g).eigenspace (χ g)) :
    ⨆ χ₀ : G →* Kˣ, F (fun g ↦ χ₀ g) = ⨆ χ, F χ := by
  refine le_antisymm (iSup_le fun χ₀ ↦ le_iSup F _) (iSup_le fun χ ↦ ?_)
  by_cases hχ : F χ = ⊥
  · simp [hχ]
  · obtain ⟨χ₀, rfl⟩ := exists_unitHom_of_iInf_eigenspace_ne_bot (ρ := ρ)
      fun h ↦ hχ (eq_bot_iff.mpr (h ▸ hF χ))
    exact le_iSup (fun ψ : G →* Kˣ ↦ F fun g ↦ ψ g) χ₀

end Group

end CancelScalars

/-! ### Independence of joint eigenspaces

Over a commutative domain acting torsion-freely.
-/

section DomainScalars

variable [CommRing K] [IsDomain K] [Module K V] [Module.IsTorsionFree K V]

/-- The joint eigenspaces of **any** family of endomorphisms, indexed by their eigenvalue
functions, are supremum-independent — no commutation and no semisimplicity. -/
lemma iSupIndep_iInf_eigenspace {ι : Type*} (f : ι → Module.End K V) :
    iSupIndep fun χ : ι → K ↦ ⨅ i, (f i).eigenspace (χ i) :=
  iSupIndep.iInf (fun i ↦ (f i).eigenspace) fun i ↦ (f i).eigenspaces_iSupIndep

/-- **Summands of a spanning family with distinct joint scalars are joint eigenspaces.** If the
`W j` span `V`, every `W j` consists of joint eigenvectors of the family `f` with eigenvalues
`g j`, and `g` is injective, then the joint eigenspace of `f` for `g k` is exactly `W k`. This is
the joint form of the eigenspace case (`n = 1`) of `Module.End.genEigenspace_eq_of_iSup_eq_top`:
the scalars of a single operator need not separate the summands, only those of the whole family. -/
theorem iInf_eigenspace_eq_of_iSup_eq_top {ι κ : Type*} (f : ι → Module.End K V)
    {W : κ → Submodule K V} {g : κ → ι → K} (hW : ∀ j, W j ≤ ⨅ i, (f i).eigenspace (g j i))
    (htop : ⨆ j, W j = ⊤) (hg : Function.Injective g) (k : κ) :
    ⨅ i, (f i).eigenspace (g k i) = W k :=
  (congrFun (((iSupIndep_iInf_eigenspace f).comp hg).le_iff_eq_of_iSup_eq_top htop |>.mp hW)
    k).symm

/-- **Joint eigenvalues outside a spanning family of joint eigenspaces do not occur.** If the
`W j` span `V` and every `W j` consists of joint eigenvectors of the family `f` with eigenvalues
`g j`, then the joint eigenspace of `f` for any eigenvalue function `χ` that is not some `g j`
is zero. -/
theorem iInf_eigenspace_eq_bot_of_iSup_eq_top {ι κ : Type*} (f : ι → Module.End K V)
    {W : κ → Submodule K V} {g : κ → ι → K} (hW : ∀ j, W j ≤ ⨅ i, (f i).eigenspace (g j i))
    (htop : ⨆ j, W j = ⊤) {χ : ι → K} (hχ : χ ∉ Set.range g) :
    ⨅ i, (f i).eigenspace (χ i) = ⊥ := by
  have hle : ⊤ ≤ ⨆ (c) (_ : c ≠ χ), ⨅ i, (f i).eigenspace (c i) :=
    htop ▸ iSup_le fun j ↦ (hW j).trans (le_iSup₂_of_le (g j) (fun h ↦ hχ ⟨j, h⟩) le_rfl)
  exact disjoint_top.mp ((iSupIndep_iInf_eigenspace f χ).mono_right hle)

/-- For a spanning family of subspaces in eigenspaces, every eigenvalue
occurs on at least one nonzero member of the family. -/
theorem _root_.Module.End.exists_ne_bot_and_eq_of_iSup_eq_top {τ : Type*}
    {W : τ → Submodule K V} {f : Module.End K V} {d : τ → K}
    (hs : (⨆ i, W i) = ⊤) (hd : ∀ i, W i ≤ f.eigenspace (d i))
    {v : V} {r : K} (hv : v ≠ 0) (he : f v = r • v) :
    ∃ i, W i ≠ ⊥ ∧ d i = r := by
  by_contra! h
  have hle : ⊤ ≤ ⨆ j, ⨆ _ : j ≠ r, f.eigenspace j := by
    rw [← hs]
    refine iSup_le fun i ↦ ?_
    by_cases hi : W i = ⊥
    · rw [hi]
      exact bot_le
    exact (hd i).trans (le_iSup₂_of_le (d i) (h i hi) le_rfl)
  exact hv (Submodule.disjoint_def.mp (f.eigenspaces_iSupIndep r) v
    (Module.End.mem_eigenspace_iff.mpr he) (hle Submodule.mem_top))

variable [MulOne G] {ρ : G →* Module.End K V}

/-- **Character-indexed independence** of the joint eigenspaces, for any representation. -/
lemma iSupIndep_iInf_eigenspace_unitHom :
    iSupIndep fun χ₀ : G →* Kˣ ↦ ⨅ g, (ρ g).eigenspace (χ₀ g) :=
  (iSupIndep_iInf_eigenspace (fun g ↦ ρ g)).comp
    fun _ _ h ↦ MonoidHom.ext fun g ↦ Units.ext (congr_fun h g)

/-- A representation on a finite module has only finitely many characters with nonzero joint
weight space. -/
instance _root_.MonoidHom.finite_nonzeroJointWeights [Module.Finite K V]
    (ρ : G →* Module.End K V) :
    Finite {χ : G →* Kˣ // (⨅ g : G, (ρ g).eigenspace (χ g)) ≠ ⊥} :=
  let _ := iSupIndep_iInf_eigenspace_unitHom (ρ := ρ).fintypeNeBotOfFiniteDimensional
  inferInstance

/-- The number of characters with nonzero joint weight space in a representation on a finite
module is bounded by the rank of the module. -/
theorem _root_.MonoidHom.natCard_nonzeroJointWeights_le_finrank [Module.Finite K V]
    (ρ : G →* Module.End K V) :
    Nat.card {χ : G →* Kˣ // (⨅ g : G, (ρ g).eigenspace (χ g)) ≠ ⊥} ≤
      Module.finrank K V := by
  let _ := iSupIndep_iInf_eigenspace_unitHom (ρ := ρ).fintypeNeBotOfFiniteDimensional
  rw [Nat.card_eq_fintype_card]
  exact iSupIndep_iInf_eigenspace_unitHom.subtype_ne_bot_le_finrank

end DomainScalars

/-! ### Invariant submodules of sums of joint eigenspaces

Over a field, a submodule mapped into itself by every member of a family of endomorphisms is
compatible with any sum of joint eigenspaces of the family: it contains every component of each of
its elements. No commutation, finiteness or semisimplicity is assumed.
-/

section InvariantSubmodule

variable [Field K] [Module K V]

/-- **An invariant submodule contains the components of its sums of joint eigenvectors.** Let `p`
be mapped into itself by every member of a family `f` of endomorphisms. If a finite sum
`∑ j ∈ s, v j` of joint eigenvectors `v j` of `f`, with pairwise distinct eigenvalue functions
`g j`, lies in `p`, then so does every `v j`. -/
theorem _root_.Submodule.mem_of_sum_mem_iInf_eigenspace {ι κ : Type*}
    {f : ι → Module.End K V} (p : Submodule K V) (hp : ∀ i, Set.MapsTo (f i) p p)
    {g : κ → ι → K} {s : Finset κ} (hg : Set.InjOn g s) {v : κ → V}
    (hv : ∀ j ∈ s, v j ∈ ⨅ i, (f i).eigenspace (g j i)) (hs : ∑ j ∈ s, v j ∈ p) {k : κ}
    (hk : k ∈ s) : v k ∈ p := by
  refine p.mem_of_sum_mem_iInf_eigenspace_of_isUnit_sub hp (g := g) ?_ hv hs hk
  intro j hj l hl hjl
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt (hg hj hl) hjl)
  exact ⟨i, (sub_ne_zero.mpr hi).isUnit⟩

/-- **Invariant submodules are graded by joint eigenspaces.** If `p` is mapped into itself by
every member of a family `f` of endomorphisms, then the part of `p` lying in a sum of joint
eigenspaces of `f`, with eigenvalue functions `g j`, is the sum of the parts of `p` lying in each of
them. The functions `g j` need not be distinct. -/
theorem _root_.Submodule.inf_iSup_iInf_eigenspace {ι κ : Type*} {f : ι → Module.End K V}
    (p : Submodule K V) (hp : ∀ i, Set.MapsTo (f i) p p) (g : κ → ι → K) :
    p ⊓ ⨆ j, ⨅ i, (f i).eigenspace (g j i) = ⨆ j, p ⊓ ⨅ i, (f i).eigenspace (g j i) := by
  -- Repeated eigenvalue functions change neither supremum: reindex both by the range of `g`.
  rw [← iSup_range' (fun c : ι → K => ⨅ i, (f i).eigenspace (c i)) g,
    ← iSup_range' (fun c : ι → K => p ⊓ ⨅ i, (f i).eigenspace (c i)) g]
  refine le_antisymm (fun m hm => ?_) (iSup_le fun c => inf_le_inf_left p
    (le_iSup (fun c : Set.range g => ⨅ i, (f i).eigenspace ((c : ι → K) i)) c))
  obtain ⟨hmp, hm⟩ := Submodule.mem_inf.mp hm
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hm
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  exact sum_mem fun c hc => Submodule.mem_iSup_of_mem c (Submodule.mem_inf.mpr
    ⟨p.mem_of_sum_mem_iInf_eigenspace hp Subtype.val_injective.injOn
      (fun c' _ => (μ c').property) hmp hc, (μ c).property⟩)

/-- **Invariant submodules over a ring that contains a field.** Let `K` be a commutative algebra
over a field `k`. If `p` is mapped into itself by an endomorphism `f`, then the part of `p` lying in
a sum of eigenspaces of `f`, with eigenvalues `μ j` in `k`, is the sum of the parts of `p` lying in
each of them. For `k = ℚ` this applies to integer eigenvalues. -/
theorem _root_.Submodule.inf_iSup_eigenspace_algebraMap {k K V κ : Type*} [Field k] [CommRing K]
    [Algebra k K] [AddCommGroup V] [Module K V] {f : Module.End K V} (p : Submodule K V)
    (hp : Set.MapsTo f p p) (μ : κ → k) :
    p ⊓ ⨆ j, f.eigenspace (algebraMap k K (μ j)) =
      ⨆ j, p ⊓ f.eigenspace (algebraMap k K (μ j)) := by
  -- Restrict scalars to `k`, which changes none of these eigenspaces.
  let := Module.compHom V (algebraMap k K)
  have : IsScalarTower k K V := .of_algebraMap_smul fun _ _ ↦ rfl
  have heig (c : k) : Module.End.eigenspace (f.restrictScalars k) c =
      (f.eigenspace (algebraMap k K c)).restrictScalars k := by
    ext x
    simp
  apply Submodule.restrictScalars_injective k K V
  simpa [heig, ← Submodule.restrictScalars_iSup, ← Submodule.restrictScalars_inf] using
    (p.restrictScalars k).inf_iSup_iInf_eigenspace (f := fun _ : Unit ↦ f.restrictScalars k)
      (fun _ ↦ hp) fun j _ ↦ μ j

/-- **Testing an invariant submodule on eigenvectors.** Let `K` be a commutative algebra over a
field `k`. Let `p` be mapped into itself by an endomorphism `f`, and contained in a sum of
eigenspaces of `f` with eigenvalues `μ j` in `k`. If `N` contains all eigenvectors of `f` in `p` for
these eigenvalues, then it contains `p`. -/
theorem _root_.Submodule.le_of_forall_mem_eigenspace_algebraMap {k K V κ : Type*} [Field k]
    [CommRing K] [Algebra k K] [AddCommGroup V] [Module K V] {f : Module.End K V}
    {p N : Submodule K V} (hp : Set.MapsTo f p p) {μ : κ → k}
    (h : p ≤ ⨆ j, f.eigenspace (algebraMap k K (μ j)))
    (hN : ∀ j, ∀ x ∈ p, x ∈ f.eigenspace (algebraMap k K (μ j)) → x ∈ N) : p ≤ N := by
  rw [← inf_eq_left.mpr h, p.inf_iSup_eigenspace_algebraMap hp]
  exact iSup_le fun j x hx ↦ hN j x hx.1 hx.2

/-- If the eigenspaces of `f` for the eigenvalues `μ j` span the space, then the eigenspaces of the
restriction of `f` to an invariant submodule `p` for the same eigenvalues span `p`. No finiteness is
assumed. -/
theorem _root_.Module.End.iSup_eigenspace_restrict_eq_top {κ : Type*} {f : Module.End K V}
    {μ : κ → K} (hf : ⨆ j, f.eigenspace (μ j) = ⊤) {p : Submodule K V} (hp : ∀ x ∈ p, f x ∈ p) :
    ⨆ j, Module.End.eigenspace (f.restrict hp) (μ j) = ⊤ := by
  have h := p.inf_iSup_eigenspace_algebraMap (f := f) hp μ
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  refine Submodule.map_injective_of_injective p.subtype_injective ?_
  rw [hf, inf_top_eq] at h
  rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
  exact (iSup_congr fun j ↦ (Submodule.inf_genEigenspace f p hp).symm).trans h.symm

end InvariantSubmodule

/-! ### Simultaneous diagonalization

The spanning statements for diagonalizable families over any field, and for semisimple families
over an algebraically closed field.
-/

section FieldScalars

variable [Field K] [Module K V]

/-- **Simultaneous diagonalization.** In finite dimension, the joint eigenspaces of a
pairwise-commuting family of diagonalizable endomorphisms exhaust the space. -/
lemma iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top [FiniteDimensional K V] {ι : Type*}
    (f : ι → Module.End K V) (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    (hdiag : ∀ i, ⨆ μ : K, (f i).eigenspace μ = ⊤) :
    (⨆ χ : ι → K, ⨅ i, (f i).eigenspace (χ i)) = ⊤ := by
  have heq (i : ι) (μ : K) : (f i).maxGenEigenspace μ = (f i).eigenspace μ :=
    (isSemisimple_of_iSup_eigenspace_eq_top (hdiag i)).isFinitelySemisimple
      |>.maxGenEigenspace_eq_eigenspace μ
  simpa only [heq] using
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      hcomm fun i ↦ by simpa only [heq] using hdiag i

/-- For a commuting family of diagonalizable maps, finitely many joint weights with
nonzero joint eigenspaces account for all eigenvalues of each member of the family. -/
theorem _root_.Module.End.exists_finite_joint_weights [FiniteDimensional K V] {τ : Type*}
    (f : τ → Module.End K V) (hc : Pairwise fun i j ↦ Commute (f i) (f j))
    (hd : ∀ i, (⨆ r, (f i).eigenspace r) = ⊤) :
    ∃ S : Set (τ → K), S.Finite ∧ (∀ χ ∈ S, (⨅ i, (f i).eigenspace (χ i)) ≠ ⊥) ∧
      ∀ i (r : K) (v : V), v ≠ 0 → f i v = r • v → ∃ χ ∈ S, χ i = r := by
  let W := fun χ : τ → K ↦ ⨅ i, (f i).eigenspace (χ i)
  have hw : (⨆ χ, W χ) = ⊤ :=
    iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top f hc hd
  refine ⟨{χ | W χ ≠ ⊥}, WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_iInf_eigenspace f),
    fun _ h ↦ h, fun i r v hv h ↦ ?_⟩
  exact Module.End.exists_ne_bot_and_eq_of_iSup_eq_top (W := W) (f := f i)
    (d := fun χ ↦ χ i) hw (fun χ ↦ iInf_le (fun j ↦ (f j).eigenspace (χ j)) i) hv h

variable [IsAlgClosed K]

/-- Over an algebraically closed field and in finite dimension, the joint eigenspaces of a
pairwise-commuting family of semisimple endomorphisms exhaust the space. -/
lemma iSup_iInf_eigenspace_eq_top_of_isSemisimple [FiniteDimensional K V] {ι : Type*}
    (f : ι → Module.End K V)
    (hcomm : Pairwise fun i j ↦ Commute (f i) (f j)) (hss : ∀ i, (f i).IsSemisimple) :
    (⨆ χ : ι → K, ⨅ i, (f i).eigenspace (χ i)) = ⊤ :=
  iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top f hcomm fun i ↦
    (hss i).iSup_eigenspace_eq_top

/-- A finite-dimensional submodule invariant under a pairwise-commuting family of
endomorphisms whose **restrictions** to it are semisimple is the supremum of its
intersections with the joint eigenspaces: the restricted family diagonalizes, with no
assumption on the ambient operators. -/
lemma iSup_inf_iInf_eigenspace_of_invariant {ι : Type*} (f : ι → Module.End K V)
    (p : Submodule K V) [FiniteDimensional K p] (hp : ∀ i, ∀ x ∈ p, f i x ∈ p)
    (hcomm : Pairwise fun i j ↦ Commute ((f i).restrict (hp i)) ((f j).restrict (hp j)))
    (hss : ∀ i, Module.End.IsSemisimple ((f i).restrict (hp i))) :
    (⨆ χ : ι → K, p ⊓ ⨅ i, (f i).eigenspace (χ i)) = p := by
  simp_rw [fun χ ↦ Submodule.inf_iInf_eigenspace_of_forall_mapsTo (f := f) p hp χ,
    ← Submodule.map_iSup,
    iSup_iInf_eigenspace_eq_top_of_isSemisimple (fun i ↦ (f i).restrict (hp i)) hcomm hss,
    Submodule.map_top, Submodule.range_subtype]

/-- **A linear form detects a common generalized eigenvector.** Over an algebraically closed field,
a non-zero linear form `τ` on a finite-dimensional space is non-zero at some vector of a common
maximal generalized eigenspace of any pairwise-commuting family of endomorphisms, since these
spaces span. -/
theorem _root_.Module.End.exists_mem_iInf_maxGenEigenspace_apply_ne_zero [FiniteDimensional K V]
    {ι : Type*} (f : ι → Module.End K V) (hcomm : Pairwise fun i j ↦ Commute (f i) (f j))
    {τ : V →ₗ[K] K} (hτ : τ ≠ 0) :
    ∃ χ : ι → K, ∃ v ∈ ⨅ i, (f i).maxGenEigenspace (χ i), τ v ≠ 0 := by
  have h_top :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f hcomm
      fun i ↦ (f i).iSup_maxGenEigenspace_eq_top
  by_contra! h
  exact hτ (LinearMap.ker_eq_top.1 (top_le_iff.1 (h_top ▸ iSup_le fun χ v hv ↦ h χ v hv)))

variable [Group G] {ρ : G →* Module.End K V}

/-- **Character-indexed spanning**: for a commuting semisimple representation of a group
over an algebraically closed field, in finite dimension, the joint eigenspaces indexed by
characters `G →* Kˣ` exhaust the space. -/
lemma iSup_iInf_eigenspace_unitHom_eq_top [FiniteDimensional K V]
    (hcomm : Pairwise fun g₁ g₂ ↦ Commute (ρ g₁) (ρ g₂))
    (hss : ∀ g, (ρ g).IsSemisimple) :
    (⨆ χ₀ : G →* Kˣ, ⨅ g, (ρ g).eigenspace (χ₀ g)) = ⊤ :=
  (iSup_unitHom_eq_iSup (fun χ ↦ ⨅ g, (ρ g).eigenspace (χ g)) fun _ ↦ le_rfl).trans
    (iSup_iInf_eigenspace_eq_top_of_isSemisimple (fun g ↦ ρ g) hcomm hss)

/-- **Character-indexed decomposition of a finite-dimensional invariant submodule**,
assuming only that the restricted representation is semisimple. -/
lemma iSup_inf_iInf_eigenspace_unitHom_of_invariant
    (p : Submodule K V) [FiniteDimensional K p] (hp : ∀ g, ∀ x ∈ p, ρ g x ∈ p)
    (hcomm : Pairwise fun g₁ g₂ ↦
      Commute ((ρ g₁).restrict (hp g₁)) ((ρ g₂).restrict (hp g₂)))
    (hss : ∀ g, Module.End.IsSemisimple ((ρ g).restrict (hp g))) :
    (⨆ χ₀ : G →* Kˣ, p ⊓ ⨅ g, (ρ g).eigenspace (χ₀ g)) = p :=
  (iSup_unitHom_eq_iSup (fun χ ↦ p ⊓ ⨅ g, (ρ g).eigenspace (χ g)) fun _ ↦ inf_le_right).trans
    (iSup_inf_iInf_eigenspace_of_invariant (fun g ↦ ρ g) p hp hcomm hss)

end FieldScalars

/-! ### Unconditional decomposition for finite commutative groups

For a finite commutative group `G` acting through `ρ : G →* Module.End K V` on any module
over a commutative domain with enough roots of unity in which `Nat.card G` is invertible — with
no finite-dimensionality assumption — the classical character projectors
`|G|⁻¹ • ∑ d, χ(d)⁻¹ • ρ d` decompose every vector into joint eigenvectors, so the joint
eigenspaces indexed by `G →* Kˣ` span. -/

section FourierProjector

variable [CommRing K] [Module K V] [Group G] [Finite G]

-- The averaging sums below need a `Fintype G`, and it has to stay file-local: as a global
-- instance (even a `private` one, which still ends up in the environment the linters see) it
-- reads as `[Finite α] → Fintype α` for *every* type `α`, because `G`'s group structure
-- is not used, and so perturbs instance resolution and `simp` normal forms library-wide.
attribute [local instance] Fintype.ofFinite

variable {ρ : G →* Module.End K V}

/-- The Fourier projector for `χ₀`, applied to a vector: the character idempotent
`TauCeti.charIdempotent χ₀` acting through `ρ`. -/
private def fourierComponent (χ₀ : G →* Kˣ) (v : V) : V :=
  Representation.asAlgebraHom ρ (charIdempotent χ₀) v

variable (ρ) in
private lemma fourierComponent_mem (χ₀ : G →* Kˣ) (v : V) (g : G) :
    fourierComponent (ρ := ρ) χ₀ v ∈ (ρ g).eigenspace (χ₀ g) := by
  rw [fourierComponent]
  exact Module.End.mem_eigenspace_iff.2 <|
    (Representation.mem_charEigenspace_iff ρ χ₀).1
      (Representation.asAlgebraHom_charIdempotent_apply_mem ρ χ₀ v) g

end FourierProjector

section FourierDecomposition

variable [CommRing K] [IsDomain K] [Module K V] [CommGroup G] [Finite G]

attribute [local instance] Fintype.ofFinite

variable {ρ : G →* Module.End K V} [HasEnoughRootsOfUnity K (Monoid.exponent G)]

private lemma sum_fourierComponent (hunit : IsUnit (Nat.card G : K)) (v : V) :
    ∑ χ₀ : G →* Kˣ, fourierComponent (ρ := ρ) χ₀ v = v := by
  simp_rw [fourierComponent, ← LinearMap.sum_apply, ← map_sum, sum_charIdempotent hunit, map_one,
    one_apply_eq_self]

omit [Finite G] in
/-- **Unconditional decomposition of an invariant submodule**: the character projectors
preserve every `ρ`-invariant submodule, so it is the supremum of its intersections with
the joint eigenspaces — again with no finite-dimensionality hypothesis. The group is finite
because `Nat.card G` is a unit. -/
theorem iSup_inf_iInf_eigenspace_unitHom_of_invariant_of_commGroup
    (hcard : IsUnit (Nat.card G : K))
    (p : Submodule K V) (hp : ∀ g, ∀ x ∈ p, ρ g x ∈ p) :
    (⨆ χ₀ : G →* Kˣ, p ⊓ ⨅ g, (ρ g).eigenspace (χ₀ g)) = p := by
  have : Finite G := TauCeti.finite_of_natCast_card_ne_zero hcard.ne_zero
  refine le_antisymm (iSup_le fun _ ↦ inf_le_left) fun v hv ↦ ?_
  rw [← sum_fourierComponent (ρ := ρ) hcard v]
  refine Submodule.sum_mem _ fun χ₀ _ ↦ Submodule.mem_iSup_of_mem χ₀ ?_
  refine Submodule.mem_inf.mpr ⟨?_, Submodule.mem_iInf _ |>.mpr fun g ↦
    fourierComponent_mem ρ χ₀ v g⟩
  rw [fourierComponent, Representation.asAlgebraHom_charIdempotent]
  simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ ↦
    Submodule.smul_mem _ _ (hp d v hv))

omit [Finite G] in
/-- **Unconditional character-indexed spanning** for a finite commutative group acting on
an arbitrary module over a commutative domain with enough roots of unity: the classical
character projectors decompose every vector, with no finite-dimensionality or
semisimplicity hypotheses. -/
theorem iSup_iInf_eigenspace_unitHom_eq_top_of_commGroup
    (hcard : IsUnit (Nat.card G : K)) :
    (⨆ χ₀ : G →* Kˣ, ⨅ g, (ρ g).eigenspace (χ₀ g)) = ⊤ := by
  simpa using iSup_inf_iInf_eigenspace_unitHom_of_invariant_of_commGroup (ρ := ρ) hcard ⊤
    fun _ _ _ ↦ Submodule.mem_top

end FourierDecomposition

end TauCeti

/-! ### Characters from joint eigenvectors of base changes -/

namespace TauCeti

open scoped TensorProduct

variable {O : Type*} [CommRing O] {k : Type*} [Field k] [Algebra O k]
  {M : Type*} [AddCommGroup M] [Module O M]

/-- **The character of a residual joint eigenvector.** Let `(T i)` be a family of endomorphisms
of an `O`-module `M`, possibly infinite and not necessarily commuting, and let `k` be a field over
`O`. A nonzero common eigenvector `f` of the base changes `(T i).baseChange k`, with eigenvalues
`a i`, defines an `O`-algebra map from the `O`-subalgebra generated by the `T i` to `k` sending
each `T i` to `a i`: every element of that subalgebra preserves the line through `f`, and its
eigenvalue there is the value of the character. -/
theorem exists_algHom_adjoin_apply_eq_of_baseChange_apply_eq_smul {ι : Type*}
    (T : ι → Module.End O M) (a : ι → k) {f : k ⊗[O] M} (hf : f ≠ 0)
    (heig : ∀ i, (T i).baseChange k f = a i • f) :
    ∃ χ : Algebra.adjoin O (Set.range T) →ₐ[O] k,
      ∀ i, χ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = a i := by
  let H := Algebra.adjoin O (Set.range T)
  let ρ : H →ₐ[O] Module.End k (k ⊗[O] M) := (Module.End.baseChangeHom O k M).comp H.val
  -- `Module.End.baseChangeHom` is `LinearMap.baseChange` bundled as an algebra map.
  have hbc (g : Module.End O M) : Module.End.baseChangeHom O k M g = g.baseChange k := rfl
  obtain ⟨χ, hχ⟩ := ρ.exists_forall_apply_eq_smul_of_adjoin_eq_top
    Algebra.adjoin_adjoin_coe_preimage hf <| by
      rintro ⟨_, _⟩ ⟨i, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨a i, (heig i).symm⟩
  refine ⟨χ, fun i ↦ ?_⟩
  have := hχ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  rw [AlgHom.comp_apply, hbc, Subalgebra.coe_val, heig] at this
  exact (smul_left_injective _ hf this).symm

end TauCeti

end
