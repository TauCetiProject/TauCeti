/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.Lie.Basic

/-!
# The central weight of an irreducible Lie module

A central element `z` of a Lie algebra `L` acts on any `L`-module `M` by a morphism of `L`-modules,
because `⁅x, ⁅z, m⁆⁆ = ⁅⁅x, z⁆, m⁆ + ⁅z, ⁅x, m⁆⁆` and the first summand vanishes. When `M` is a
finite-dimensional irreducible module over an algebraically closed field, Schur's lemma turns that
morphism into a scalar, and the scalar depends linearly on `z`: the **central weight** of `M`, an
element of `Module.Dual K (LieAlgebra.center K L)`.

Unlike the weights of a Cartan subalgebra on a finite-dimensional module over a semisimple Lie
algebra, the central weight carries **no integrality constraint**: it is recorded here as a plain
element of `Module.Dual K (LieAlgebra.center K L)`, with no lattice condition attached. For
`gl n K`, whose centre is the scalar matrices
(`TauCeti.center_matrix_toSubmodule_eq_span_one`), the central weight is the scalar by which the
identity matrix acts, and for `n > 0` in characteristic zero that scalar is an arbitrary element of
`K`: twisting a module by the character `(c / n) • Matrix.trace` shifts it by `c`, so none of the
integrality that the general linear *group* imposes on the central characters of its representations
survives here. That twist needs `n` invertible; when the characteristic divides `n` the identity
matrix lies in `⁅gl n K, gl n K⁆ = sl n K` and the scalars that occur can be constrained, so what is
claimed in general is only the absence of a lattice condition, not that every scalar occurs.

Algebraic closedness is essential and not a convenience: over `ℝ` the one-dimensional abelian Lie
algebra acting on `ℝ²` by the rotation generator is irreducible, is its own centre, and no scalar
describes its action.

## Main definitions

* `TauCeti.centralEnd`: the action of a central element on an `L`-module, as a morphism of
  `L`-modules.
* `TauCeti.centralWeight`: the central weight of a finite-dimensional irreducible module over an
  algebraically closed field, a linear functional on `LieAlgebra.center K L`.

## Main results

* `TauCeti.exists_forall_apply_eq_smul` is **Schur's lemma** for Lie modules: over an algebraically
  closed field, a morphism of a finite-dimensional irreducible `L`-module to itself is a scalar. Its
  companion `TauCeti.eq_of_forall_lie_eq_smul` says that the scalar describing the action of a
  single element of `L` on a faithful module is unique, which is what makes `centralWeight`
  well defined and linear.
* `TauCeti.forall_apply_eq_smul_of_apply_eq_smul` and its central-element form
  `TauCeti.forall_lie_eq_smul_of_lie_eq_smul` are the half of Schur's lemma that needs neither
  algebraic closedness nor finite-dimensionality: a scalar already known on one nonzero vector of
  an irreducible module describes the whole action.
* `TauCeti.lie_center_apply_eq_smul_of_lieSpan_eq_top`: a central element acting by a scalar on
  the image of a generator under a map of modules over a Lie ideal acts by that scalar on the whole
  image.
* `TauCeti.exists_centralWeight_of_isIrreducible`: the centre acts by a central weight, in
  existential form.
* `TauCeti.lie_eq_centralWeight_smul` and `TauCeti.toEnd_eq_centralWeight_smul` are the defining
  property of the central weight, and `TauCeti.centralWeight_eq_of_forall_lie_eq_smul` its
  characterization.
* `TauCeti.centralWeight_eq_of_ne_zero`: the central weight is an isomorphism invariant, shared by
  any two irreducible modules joined by a nonzero morphism.
* `TauCeti.isIrreducible_of_sup_center_eq_top`: a Lie subalgebra whose sum with the centre is all of
  `L` already acts irreducibly. This is the mechanism by which a reductive Lie algebra hands its
  irreducibles down to its derived ideal, the centre contributing only the scalars recorded by
  `centralWeight`. Its generalization
  `TauCeti.isIrreducible_of_sup_center_eq_top_of_forall_exists_lie_eq_smul` takes those scalars as
  a hypothesis instead, and so applies over any commutative ring.

## Implementation notes

Schur's lemma is proved through `LieModuleHom.ker`: `f - c • LieModuleHom.id` is again a morphism of
`L`-modules, so its kernel is a Lie submodule, and it is nonzero because `c` was chosen to be an
eigenvalue of the underlying linear map. That is why the ambient hypotheses are
`FiniteDimensional K M` and `IsAlgClosed K`, exactly the hypotheses of
`Module.End.exists_eigenvalue`.

`TauCeti.eq_of_forall_lie_eq_smul` is stated for any bracket action and any faithful scalar action,
rather than under an irreducibility hypothesis, since uniqueness of the scalar needs nothing else.
A nontrivial module over a division ring is faithful, which is how the central weight uses it.
-/

public section

namespace TauCeti

open LieAlgebra LieModule

universe u v w x

/-! ### Uniqueness of the scalar by which an element acts -/

section Uniqueness

variable {K : Type u} {L : Type v} {M : Type w} [SMul K M] [FaithfulSMul K M] [Bracket L M]

/-- **The scalar by which an element of `L` acts is unique.** When `K` acts faithfully on `M`, two
scalars that both describe the action of `x` agree; no irreducibility is needed. -/
theorem eq_of_forall_lie_eq_smul {x : L} {c d : K}
    (hc : ∀ m : M, ⁅x, m⁆ = c • m) (hd : ∀ m : M, ⁅x, m⁆ = d • m) : c = d :=
  FaithfulSMul.eq_of_smul_eq_smul fun m ↦ (hc m).symm.trans (hd m)

end Uniqueness

/-! ### Schur's lemma for Lie modules -/

section ScalarPropagation

variable (K : Type u) [CommRing K] (L : Type v) [LieRing L] [LieAlgebra K L]
variable (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable [LieModule.IsIrreducible K L M]

/-- **A morphism of an irreducible module that scales one nonzero vector scales every vector.** The
vectors `f` scales by `c` are the kernel of `f - c • id`, a Lie submodule, nonzero by hypothesis
and therefore everything. Neither finite-dimensionality nor algebraic closedness enters: those are
what `TauCeti.exists_forall_apply_eq_smul` needs to produce the scalar in the first place. -/
theorem forall_apply_eq_smul_of_apply_eq_smul (f : M →ₗ⁅K,L⁆ M) {c : K} {m₀ : M} (hm₀ : m₀ ≠ 0)
    (h : f m₀ = c • m₀) (m : M) : f m = c • m := by
  have hmem (y : M) : y ∈ (f - c • LieModuleHom.id).ker ↔ f y = c • y := by simp [sub_eq_zero]
  have htop : (f - c • LieModuleHom.id).ker = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦
      hm₀ <| (LieSubmodule.mem_bot m₀).1 (hbot ▸ (hmem m₀).2 h)
  exact (hmem m).1 (htop ▸ LieSubmodule.mem_top m)

end ScalarPropagation

section Schur

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
variable (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable [LieModule.IsIrreducible K L M]

variable [IsAlgClosed K] [FiniteDimensional K M]

/-- **Schur's lemma for Lie modules.** Over an algebraically closed field, a morphism of a
finite-dimensional irreducible `L`-module to itself is multiplication by a scalar: an eigenvalue
exists, and the corresponding eigenspace is a nonzero Lie submodule, hence everything. -/
theorem exists_forall_apply_eq_smul (f : M →ₗ⁅K,L⁆ M) : ∃ c : K, ∀ m : M, f m = c • m := by
  have _i : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f : M →ₗ[K] M)
  obtain ⟨m₀, hm₀mem, hm₀⟩ := hc.exists_hasEigenvector
  exact ⟨c, forall_apply_eq_smul_of_apply_eq_smul K L M f hm₀
    (Module.End.mem_eigenspace_iff.1 hm₀mem)⟩

end Schur

/-! ### The action of a central element -/

section CentralEnd

variable (K : Type u) [CommRing K] (L : Type v) [LieRing L] [LieAlgebra K L]
variable (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- **The action of a central element, as a morphism of `L`-modules.** The Leibniz rule
`⁅x, ⁅z, m⁆⁆ = ⁅⁅x, z⁆, m⁆ + ⁅z, ⁅x, m⁆⁆` has vanishing first summand exactly because `z` is
central, so `⁅z, -⁆` commutes with the action of every element of `L`. -/
def centralEnd (z : LieAlgebra.center K L) : M →ₗ⁅K,L⁆ M where
  toFun m := ⁅(z : L), m⁆
  map_add' := lie_add (z : L)
  map_smul' t m := lie_smul t (z : L) m
  map_lie' {x m} := (lie_lie_comm_of_lie_eq_zero
    ((LieModule.mem_maxTrivSubmodule K L L (z : L)).1 z.property x) m).symm

@[simp]
theorem centralEnd_apply (z : LieAlgebra.center K L) (m : M) :
    centralEnd K L M z m = ⁅(z : L), m⁆ :=
  (rfl)

variable {K L M}

/-- A central element acting by a scalar on a cyclic generator acts by that scalar
on the entire Lie module. -/
theorem lie_center_eq_smul_of_lieSpan_eq_top {v : M}
    (hv : LieSubmodule.lieSpan K L {v} = ⊤) (z : LieAlgebra.center K L)
    {c : K} (h : ⁅(z : L), v⁆ = c • v) (m : M) : ⁅(z : L), m⁆ = c • m := by
  have he := LieModuleHom.ext_of_lieSpan_eq_top hv
    (f := centralEnd K L M z) (g := c • LieModuleHom.id)
    (Set.eqOn_singleton.mpr (by simpa using h))
  simpa using LieModuleHom.congr_fun he m

end CentralEnd

section CentralScalar

variable (K : Type u) [CommRing K] (L : Type v) [LieRing L] [LieAlgebra K L]
variable (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable [LieModule.IsIrreducible K L M]

/-- **A central element scaling one nonzero vector of an irreducible module scales every vector**:
`TauCeti.forall_apply_eq_smul_of_apply_eq_smul` applied to `TauCeti.centralEnd`. Where the scalar
is known in advance — read off a highest weight vector, say — this replaces the appeal to Schur's
lemma, and with it the hypotheses of algebraic closedness and finite-dimensionality. -/
theorem forall_lie_eq_smul_of_lie_eq_smul (z : LieAlgebra.center K L) {c : K} {m₀ : M}
    (hm₀ : m₀ ≠ 0) (h : ⁅(z : L), m₀⁆ = c • m₀) (m : M) : ⁅(z : L), m⁆ = c • m :=
  forall_apply_eq_smul_of_apply_eq_smul K L M (centralEnd K L M z) hm₀ h m

end CentralScalar

section CentralScalarOnImage

variable {K : Type u} [CommRing K] {L : Type v} [LieRing L] [LieAlgebra K L] {I : LieIdeal K L}
variable {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule I M]
variable {N : Type x} [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]

/-- **A central element scaling the image of a generator scales the whole image.** If `M` is
generated by `v` over a Lie ideal `I` and a central element `z` acts on `f v` by `c`, it acts by `c`
on the whole image of the `I`-module map `f`: the maps `⁅z, f -⁆` and `c • f` both commute with `I`
and agree on `v`. -/
theorem lie_center_apply_eq_smul_of_lieSpan_eq_top {v : M}
    (hv : LieSubmodule.lieSpan K I {v} = ⊤) (f : M →ₗ⁅K,I⁆ N) (z : LieAlgebra.center K L)
    {c : K} (h : ⁅(z : L), f v⁆ = c • f v) (m : M) : ⁅(z : L), f m⁆ = c • f m := by
  -- `⁅z, -⁆` restricted to `I`, remembered only through its values.
  obtain ⟨e, he⟩ : ∃ e : N →ₗ⁅K,I⁆ N, ∀ n, e n = ⁅(z : L), n⁆ :=
    ⟨(centralEnd K L N z).restrictLie I, centralEnd_apply K L N z⟩
  have key := LieModuleHom.ext_of_lieSpan_eq_top hv (f := e.comp f) (g := c • f)
    (Set.eqOn_singleton.mpr (by simpa [he] using h))
  simpa [he] using LieModuleHom.congr_fun key m

end CentralScalarOnImage

/-! ### The central weight -/

section CentralWeight

variable (K : Type u) [Field K] [IsAlgClosed K] (L : Type v) [LieRing L] [LieAlgebra K L]
variable (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable [FiniteDimensional K M] [LieModule.IsIrreducible K L M]

/-- **A central element acts by a scalar** on a finite-dimensional irreducible module over an
algebraically closed field: `TauCeti.exists_forall_apply_eq_smul` applied to
`TauCeti.centralEnd`. -/
theorem exists_forall_lie_eq_smul (z : LieAlgebra.center K L) :
    ∃ c : K, ∀ m : M, ⁅(z : L), m⁆ = c • m := by
  obtain ⟨c, hc⟩ := exists_forall_apply_eq_smul K L M (centralEnd K L M z)
  exact ⟨c, fun m ↦ by simpa using hc m⟩

/-- **The central weight** of a finite-dimensional irreducible module over an algebraically closed
field: the linear functional on `LieAlgebra.center K L` recording the scalar by which each central
element acts. -/
noncomputable def centralWeight : Module.Dual K (LieAlgebra.center K L) where
  toFun z := (exists_forall_lie_eq_smul K L M z).choose
  map_add' z w := by
    have _i : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
    refine eq_of_forall_lie_eq_smul (exists_forall_lie_eq_smul K L M (z + w)).choose_spec
      fun m ↦ ?_
    rw [LieSubmodule.coe_add, add_lie, (exists_forall_lie_eq_smul K L M z).choose_spec,
      (exists_forall_lie_eq_smul K L M w).choose_spec, add_smul]
  map_smul' t z := by
    have _i : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
    refine eq_of_forall_lie_eq_smul (exists_forall_lie_eq_smul K L M (t • z)).choose_spec
      fun m ↦ ?_
    rw [LieSubmodule.coe_smul, smul_lie, (exists_forall_lie_eq_smul K L M z).choose_spec,
      RingHom.id_apply, smul_eq_mul, mul_smul]

/-- **The defining property of the central weight**: a central element acts by the scalar the
weight assigns to it. -/
theorem lie_eq_centralWeight_smul (z : LieAlgebra.center K L) (m : M) :
    ⁅(z : L), m⁆ = centralWeight K L M z • m :=
  (exists_forall_lie_eq_smul K L M z).choose_spec m

/-- **The central weight is characterized by its defining property**: any scalar describing the
action of a central element is its value. -/
theorem centralWeight_eq_of_forall_lie_eq_smul {z : LieAlgebra.center K L} {c : K}
    (h : ∀ m : M, ⁅(z : L), m⁆ = c • m) : centralWeight K L M z = c :=
  have _i : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  eq_of_forall_lie_eq_smul (lie_eq_centralWeight_smul K L M z) h

/-- The central weight, read as a statement about the representation `LieModule.toEnd`: a central
element acts by a scalar multiple of the identity. -/
theorem toEnd_eq_centralWeight_smul (z : LieAlgebra.center K L) :
    LieModule.toEnd K L M (z : L) = centralWeight K L M z • LinearMap.id := by
  ext m
  simpa using lie_eq_centralWeight_smul K L M z m

/-- A central element is in the kernel of the representation exactly when the central weight
vanishes on it. -/
theorem centralWeight_eq_zero_iff (z : LieAlgebra.center K L) :
    centralWeight K L M z = 0 ↔ (z : L) ∈ LieModule.ker K L M := by
  rw [LieModule.mem_ker]
  refine ⟨fun h m ↦ ?_, fun h ↦ centralWeight_eq_of_forall_lie_eq_smul K L M fun m ↦ ?_⟩
  · rw [lie_eq_centralWeight_smul K L M z m, h, zero_smul]
  · rw [h m, zero_smul]

/-- **The centre acts by a central weight**, in existential form: there is a linear functional on
`LieAlgebra.center K L` by which every central element acts. The named witness is
`TauCeti.centralWeight`. The statement needs neither `[CharZero K]` nor `[FiniteDimensional K L]`.
-/
theorem exists_centralWeight_of_isIrreducible :
    ∃ xi : Module.Dual K (LieAlgebra.center K L),
      ∀ (z : LieAlgebra.center K L) (m : M), ⁅(z : L), m⁆ = xi z • m :=
  ⟨centralWeight K L M, lie_eq_centralWeight_smul K L M⟩

/-- **Every `K`-submodule of `M` is stable under the centre.** The centre acts by scalars, and a
submodule is stable under scalars; irreducibility of `M` puts no constraint on the submodules of the
underlying vector space. -/
theorem lie_mem_of_mem_center (z : LieAlgebra.center K L) {N : Submodule K M} {m : M}
    (hm : m ∈ N) : ⁅(z : L), m⁆ ∈ N := by
  rw [lie_eq_centralWeight_smul K L M z m]
  exact N.smul_mem _ hm

end CentralWeight

/-! ### Invariance and descent to a subalgebra -/

section Transfer

variable (K : Type u) [Field K] [IsAlgClosed K] (L : Type v) [LieRing L] [LieAlgebra K L]
variable (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable (N : Type x) [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]
variable [FiniteDimensional K M] [LieModule.IsIrreducible K L M]
variable [FiniteDimensional K N] [LieModule.IsIrreducible K L N]

/-- **The central weight is an isomorphism invariant.** Two irreducible modules joined by a nonzero
morphism, in particular two equivalent ones, have the same central weight, so the weight is an
invariant of the isomorphism class and can be used to separate irreducibles. -/
theorem centralWeight_eq_of_ne_zero {f : M →ₗ⁅K,L⁆ N} (hf : f ≠ 0) :
    centralWeight K L N = centralWeight K L M := by
  obtain ⟨m, hm⟩ : ∃ m, f m ≠ 0 := by simpa [DFunLike.ne_iff] using hf
  ext z
  refine smul_left_injective K hm ?_
  dsimp only
  rw [← lie_eq_centralWeight_smul K L N z, ← map_smul, ← lie_eq_centralWeight_smul K L M z,
    LieModuleHom.map_lie]

end Transfer

section DescentOfScalars

variable (K : Type u) [CommRing K] (L : Type v) [LieRing L] [LieAlgebra K L]
variable (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M]
variable [LieModule.IsIrreducible K L M]

/-- **Irreducibility descends to a subalgebra complementing a centre that acts by scalars.** If
`L' ⊔ center K L` is all of `L` as a subspace and every central element acts by a scalar, then a
submodule for `L'` is already a submodule for `L`, since the missing central directions only
rescale. The scalars are a hypothesis rather than a conclusion here, so neither algebraic
closedness nor finite-dimensionality is needed;
`TauCeti.isIrreducible_of_sup_center_eq_top` is the case where Schur's lemma supplies them. -/
theorem isIrreducible_of_sup_center_eq_top_of_forall_exists_lie_eq_smul (L' : LieSubalgebra K L)
    (h : L'.toSubmodule ⊔ (LieAlgebra.center K L).toSubmodule = ⊤)
    (hc : ∀ z : LieAlgebra.center K L, ∃ c : K, ∀ m : M, ⁅(z : L), m⁆ = c • m) :
    LieModule.IsIrreducible K L' M := by
  have _i : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  refine LieModule.IsIrreducible.mk fun P hP ↦ ?_
  let P' : LieSubmodule K L M :=
    { __ := P.toSubmodule
      lie_mem := fun {x m} hm ↦ by
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top (x := x))
        -- `hc` speaks of `⟨z, hz⟩ : center K L`, whose coercion back to `L` is `z` only up to
        -- unfolding; ascribing the type at the destructuring puts the hypothesis in terms of `z`.
        obtain ⟨c, hcz⟩ : ∃ c : K, ∀ m : M, ⁅z, m⁆ = c • m := hc ⟨z, hz⟩
        rw [add_lie, hcz m]
        exact P.toSubmodule.add_mem (by simpa using P.lie_mem (x := (⟨y, hy⟩ : L')) hm)
          (P.toSubmodule.smul_mem c hm) }
  have hP' : P' = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top P').resolve_left fun hbot ↦
    hP <| (LieSubmodule.toSubmodule_eq_bot P).1 (congrArg LieSubmodule.toSubmodule hbot)
  exact (LieSubmodule.toSubmodule_eq_top P).1 (congrArg LieSubmodule.toSubmodule hP')

end DescentOfScalars

section Descent

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
variable (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable [LieModule.IsIrreducible K L M]

variable [IsAlgClosed K] [FiniteDimensional K M]

/-- **Irreducibility descends to a subalgebra complementing the centre.** If `L' ⊔ center K L` is
all of `L` as a subspace, then a submodule for `L'` is already a submodule for `L`, because the
missing central directions act by scalars (`TauCeti.exists_forall_lie_eq_smul`). Applied to the
derived ideal of a reductive Lie algebra, this is the statement that an irreducible module over a
reductive algebra stays irreducible over its semisimple part, the centre contributing only the
scalars recorded by `TauCeti.centralWeight`. -/
theorem isIrreducible_of_sup_center_eq_top (L' : LieSubalgebra K L)
    (h : L'.toSubmodule ⊔ (LieAlgebra.center K L).toSubmodule = ⊤) :
    LieModule.IsIrreducible K L' M :=
  isIrreducible_of_sup_center_eq_top_of_forall_exists_lie_eq_smul K L M L' h
    (exists_forall_lie_eq_smul K L M)

end Descent

end TauCeti
