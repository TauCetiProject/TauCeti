/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.ContAction
public import Mathlib.CategoryTheory.Galois.Examples
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import TauCeti.CategoryTheory.Action.EssentiallySmall
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# A profinite group is the fundamental group of its finite continuous actions

Let `G` be a topological group. Mathlib shows that finite sets with a continuous `G`-action form
a Galois category `ContAction FintypeCat G`. This file shows that the forgetful functor to finite
sets is a fibre functor and that, when `G` is profinite (compact, Hausdorff and totally
disconnected), `G` itself is a fundamental group of it in the sense of
`CategoryTheory.PreGaloisCategory.IsFundamentalGroup`. Consequently
`CategoryTheory.PreGaloisCategory.toAutMulEquiv` identifies `G` with the automorphism group of the
forgetful functor, as groups and as topological spaces.

Recognising a category as equivalent to `ContAction FintypeCat G` therefore computes the
fundamental group of a fibre functor: for instance, Galois theory identifies finite étale
algebras over a field with finite continuous sets under its absolute Galois group.

The two inputs are that a connected finite continuous `G`-set is a transitive `G`-set, since an
orbit is a subobject (`ContAction.isPretransitive_of_isConnected`), and that a nontrivial element
of a profinite group moves a coset of some open normal subgroup
(`ContAction.eq_one_of_forall_smul_eq`).

The functor `ContAction.toAction` views finite continuous sets as `G`-sets. Its maps act on
points as the fiber functor does (`ContAction.toAction_map_hom_apply`).

The file also records basic facts about the underlying sets of finite continuous `G`-sets
(`ContAction.fiberFunctor`): a finite `G`-set is continuous exactly when its stabilizers are open
(`Action.isContinuous_iff_isOpen_stabilizer`), morphisms are the `G`-maps of underlying sets
(`ContAction.fiberHomEquiv`), and points of underlying sets lift to pullbacks
(`ContAction.exists_fiberFunctor_pullback`). A homomorphism with open kernel from `G` to the
permutations of a finite set gives a finite continuous `G`-set (`MonoidHom.toContAction`). For
example, a finite discrete group acts on itself by left multiplication (`ContAction.leftRegular`).

## Main results

* `Action.isContinuous_iff_isOpen_stabilizer`: an action on a finite set is continuous exactly
  when its stabilizers are open.
* `ContAction.isPretransitive_of_isConnected`: `G` acts transitively on a connected object of
  `ContAction FintypeCat G`.
* `ContAction.mulActionHom_ext_of_isConnected`: `G`-maps out of a connected finite continuous
  `G`-set are determined by their value at one point.
* `ContAction.instIsFundamentalGroup`: a profinite group `G` is a fundamental group of the
  forgetful fibre functor on `ContAction FintypeCat G`.

## References

* H. W. Lenstra, *Galois theory for schemes*, Example 3.5 and Theorem 3.17.
-/

public section

open CategoryTheory Limits PreGaloisCategory FintypeCatDiscrete

universe u v

/-- The space underlying an action on a finite set is discrete, since `FintypeCatDiscrete` gives
finite sets the discrete topology. -/
instance Action.discreteTopology_forget₂_obj {G : Type v} [Monoid G] (X : Action FintypeCat.{u} G) :
    DiscreteTopology ((forget₂ (Action FintypeCat.{u} G) TopCat).obj X) :=
  inferInstanceAs (DiscreteTopology X.V)

/-- An action on a finite set is continuous exactly when its stabilizers are open, since the
underlying space carries the discrete topology. -/
theorem Action.isContinuous_iff_isOpen_stabilizer {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : Action FintypeCat.{u} G) :
    Action.isContinuous FintypeCat G X ↔ ∀ x : X.V, IsOpen (MulAction.stabilizer G x : Set G) :=
  continuousSMul_iff_stabilizer_isOpen (X := (forget₂ (Action FintypeCat.{u} G) TopCat).obj X)

namespace ContAction

section

variable (G : Type v) [Monoid G] [TopologicalSpace G]

/-- View finite continuous sets as `G`-sets. -/
-- The comparison with the fiber functor uses the underlying sets of the finite actions.
@[expose]
def toAction : ContAction FintypeCat.{u} G ⥤ Action (Type u) G :=
  (Action.isContinuous FintypeCat G).ι ⋙ FintypeCat.incl.mapAction G

/-- The underlying set of a finite continuous `G`-set, as a functor to types. -/
abbrev fiberFunctor : ContAction FintypeCat.{u} G ⥤ Type u :=
  forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u} ⋙ FintypeCat.incl

variable {G} in
/-- Forgetting the action after inclusion gives the fiber map on points. -/
@[simp]
theorem toAction_map_hom_apply {S T : ContAction FintypeCat.{u} G} (f : T ⟶ S)
    (t : T.obj.V) : ((toAction G).map f).hom t = (fiberFunctor G).map f t :=
  -- mapAction applies FintypeCat.incl to the same underlying map that forget₂
  -- takes in fiberFunctor. Neither changes its value or the carrier.
  (rfl)

variable {G}

/-- `G` acts on the underlying set of a finite continuous `G`-set. -/
instance instMulActionFiberFunctorObj (S : ContAction FintypeCat.{u} G) :
    MulAction G ((fiberFunctor G).obj S) :=
  inferInstanceAs (MulAction G S.obj.V)

/-- Morphisms of finite continuous `G`-sets are `G`-equivariant. -/
theorem fiberFunctor_map_smul {S T : ContAction FintypeCat.{u} G} (f : S ⟶ T) (g : G)
    (s : (fiberFunctor G).obj S) :
    (fiberFunctor G).map f (g • s) = g • (fiberFunctor G).map f s :=
  ConcreteCategory.congr_hom (f.hom.comm g) s

/-- A morphism of finite continuous `G`-sets as a `G`-map of underlying sets. -/
@[expose]
def fiberHom {S T : ContAction FintypeCat.{u} G} (f : S ⟶ T) :
    (fiberFunctor G).obj S →[G] (fiberFunctor G).obj T where
  toFun := (fiberFunctor G).map f
  map_smul' := fiberFunctor_map_smul f

/-- `fiberHom f` applies `f` to underlying points. -/
theorem fiberHom_apply {S T : ContAction FintypeCat.{u} G} (f : S ⟶ T)
    (s : (fiberFunctor G).obj S) : fiberHom f s = (fiberFunctor G).map f s :=
  (rfl)

/-- Morphisms of finite continuous `G`-sets are the `G`-maps of underlying sets. -/
def fiberHomEquiv {S T : ContAction FintypeCat.{u} G} :
    (S ⟶ T) ≃ ((fiberFunctor G).obj S →[G] (fiberFunctor G).obj T) where
  toFun := fiberHom
  invFun u := ObjectProperty.homMk
    { hom := FintypeCat.homMk u
      comm g := ConcreteCategory.hom_ext _ _ (map_smul u g) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `fiberHomEquiv` sends a morphism to its map of underlying sets. Not `@[simp]`, since `simp`
unfolds the abbreviation `fiberFunctor`. -/
theorem fiberHomEquiv_apply {S T : ContAction FintypeCat.{u} G} (f : S ⟶ T) :
    fiberHomEquiv f = fiberHom f :=
  (rfl)

/-- The morphism attached to a `G`-map `u` is `u` on underlying sets. Not `@[simp]`, since `simp`
unfolds the abbreviation `fiberFunctor`. -/
theorem fiberFunctor_map_fiberHomEquiv_symm (S T : ContAction FintypeCat.{u} G)
    (u : (fiberFunctor G).obj S →[G] (fiberFunctor G).obj T) (s : (fiberFunctor G).obj S) :
    (fiberFunctor G).map (fiberHomEquiv.symm u) s = u s :=
  (rfl)

end

/-- Stabilizers of points of a finite continuous `G`-set are open. Here `G` is a group with any
topology. -/
theorem isOpen_stabilizer {G : Type v} [Group G] [TopologicalSpace G]
    (S : ContAction FintypeCat.{u} G) (s : (fiberFunctor G).obj S) :
    IsOpen (MulAction.stabilizer G s : Set G) :=
  -- `g` acts on `(fiberFunctor G).obj S` and on the underlying space of `S.obj` by the map of
  -- `S.obj.ρ g`, and both sets are `S.obj.V`. Hence the two stabilizers agree by definition.
  have : ContinuousSMul G ((forget₂ (Action FintypeCat.{u} G) TopCat).obj S.obj) := S.property
  stabilizer_isOpen G (X := (forget₂ (Action FintypeCat.{u} G) TopCat).obj S.obj) s

end ContAction

namespace MonoidHom

open ContAction

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {A B C : Type u} [Finite A] [Finite B] [Finite C]

/-- The finite continuous `G`-set given by a homomorphism `ρ : G →* Equiv.Perm A` with open kernel
into the permutations of a finite set `A`. -/
noncomputable def toContAction (ρ : G →* Equiv.Perm A) (hρ : IsOpen (ρ.ker : Set G)) :
    ContAction FintypeCat.{u} G :=
  have : Fintype A := Fintype.ofFinite A
  let : MulAction G A := .compHom A ρ
  -- By `Action.FintypeCat.ofMulAction_apply`, `g` acts on the underlying space by `ρ g`. This lemma
  -- is stated for the finite set `A` and does not rewrite the action on the space, whose points are
  -- those of `A` by definition of `forget₂`; so the last argument is an equation in `A`.
  ⟨Action.FintypeCat.ofMulAction G (FintypeCat.of A), TauCeti.continuousSMul_of_isOpen_subgroup hρ
    fun _ hg (a : A) ↦ DFunLike.congr_fun (MonoidHom.mem_ker.1 hg) a⟩

variable (ρ : G →* Equiv.Perm A) (hρ : IsOpen (ρ.ker : Set G))
  {ρ' : G →* Equiv.Perm B} {hρ' : IsOpen (ρ'.ker : Set G)}
  {ρ'' : G →* Equiv.Perm C} {hρ'' : IsOpen (ρ''.ker : Set G)}

/-- The underlying set of `ρ.toContAction hρ` is the set `A` on which `ρ` acts. -/
noncomputable def toContActionFiberEquiv : (fiberFunctor G).obj (ρ.toContAction hρ) ≃ A :=
  Equiv.refl _

/-- An element `g` acts on `ρ.toContAction hρ` by the permutation `ρ g`. Not `@[simp]`, since `simp`
unfolds the abbreviation `ContAction.fiberFunctor`. -/
theorem toContActionFiberEquiv_smul (g : G) (x : (fiberFunctor G).obj (ρ.toContAction hρ)) :
    ρ.toContActionFiberEquiv hρ (g • x) = ρ g (ρ.toContActionFiberEquiv hρ x) :=
  -- This is `Action.FintypeCat.ofMulAction_apply`, where `A` is written as the underlying set of
  -- `ρ.toContAction hρ`. The two agree by definition, and `toContActionFiberEquiv` is the identity.
  (rfl)

/-- A map `f : A → B` that intertwines `ρ` and `ρ'` is a morphism from `ρ.toContAction hρ` to
`ρ'.toContAction hρ'`. -/
noncomputable def toContActionHom (f : A → B) (hf : ∀ g a, f (ρ g a) = ρ' g (f a)) :
    ρ.toContAction hρ ⟶ ρ'.toContAction hρ' :=
  fiberHomEquiv.symm ⟨f, hf⟩

/-- On underlying sets, `ρ.toContActionHom hρ f hf` is the map `f`. Not `@[simp]`, since `simp`
unfolds the abbreviation `ContAction.fiberFunctor`. -/
theorem toContActionFiberEquiv_map_toContActionHom (f : A → B)
    (hf : ∀ g a, f (ρ g a) = ρ' g (f a)) (x : (fiberFunctor G).obj (ρ.toContAction hρ)) :
    ρ'.toContActionFiberEquiv hρ' ((fiberFunctor G).map (ρ.toContActionHom hρ f hf) x) =
      f (ρ.toContActionFiberEquiv hρ x) :=
  (rfl)

/-- The identity map gives the identity morphism. -/
@[simp]
theorem toContActionHom_id :
    ρ.toContActionHom hρ (hρ' := hρ) _root_.id (fun _ _ ↦ rfl) = 𝟙 (ρ.toContAction hρ) :=
  (rfl)

/-- A composite of maps gives the composite of the morphisms. Not `@[simp]`, since the left side
does not determine the action `ρ'` on `B`, so that `simp` cannot apply the lemma. -/
theorem toContActionHom_comp (f : A → B) (hf : ∀ g a, f (ρ g a) = ρ' g (f a)) (f' : B → C)
    (hf' : ∀ g b, f' (ρ' g b) = ρ'' g (f' b)) :
    (ρ.toContActionHom hρ (f' ∘ f) fun g a ↦ (congrArg f' (hf g a)).trans (hf' g _) :
      ρ.toContAction hρ ⟶ ρ''.toContAction hρ'') =
        ρ.toContActionHom hρ (hρ' := hρ') f hf ≫ ρ'.toContActionHom hρ' f' hf' :=
  (rfl)

end MonoidHom

namespace ContAction

section LeftRegular

variable (G : Type u) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- The left regular `G`-set: a finite discrete group `G` acting on itself by left
multiplication, as a finite continuous `G`-set. -/
noncomputable def leftRegular : ContAction FintypeCat.{u} G :=
  (MulAction.toPermHom G G).toContAction (isOpen_discrete _)

/-- The underlying set of the left regular `G`-set is `G`. -/
noncomputable def leftRegularFiberEquiv : (fiberFunctor G).obj (leftRegular G) ≃ G :=
  (MulAction.toPermHom G G).toContActionFiberEquiv _

/-- `G` acts on the underlying set of the left regular `G`-set by left multiplication. -/
theorem leftRegularFiberEquiv_smul (g : G) (x : (fiberFunctor G).obj (leftRegular G)) :
    leftRegularFiberEquiv G (g • x) = g * leftRegularFiberEquiv G x :=
  (MulAction.toPermHom G G).toContActionFiberEquiv_smul _ g x

end LeftRegular

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The forgetful functor from finite continuous `G`-sets to finite sets is a fibre functor. -/
noncomputable instance : FiberFunctor (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) :=
  inferInstanceAs <|
    FiberFunctor ((Action.isContinuous FintypeCat G).ι ⋙ Action.forget FintypeCat G)

/-- `G` acts on the underlying finite set of a finite continuous `G`-set. -/
instance instMulActionObjForget₂ (X : ContAction FintypeCat.{u} G) :
    MulAction G ((forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}).obj X) :=
  inferInstanceAs (MulAction G X.obj.V)

/-- A connected finite continuous `G`-set is connected as a finite `G`-set: its subobjects as a
finite `G`-set are again continuous. -/
theorem isConnected_obj (X : ContAction FintypeCat.{u} G) [IsConnected X] : IsConnected X.obj where
  notInitial := (not_initial_iff_fiber_nonempty (Action.forget FintypeCat G) X.obj).mpr
    (nonempty_fiber_of_isConnected (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) X)
  noTrivialComponent Y i _ hY := by
    have hYc : Action.isContinuous FintypeCat G Y :=
      (Action.isContinuous FintypeCat G).prop_of_mono i X.property
    let j : (⟨Y, hYc⟩ : ContAction FintypeCat.{u} G) ⟶ X := ObjectProperty.homMk i
    have : Mono j := (Action.isContinuous FintypeCat G).ι.mono_of_mono_map ‹_›
    obtain ⟨y⟩ := (not_initial_iff_fiber_nonempty (Action.forget FintypeCat G) Y).mp hY
    have : IsIso j := IsConnected.noTrivialComponent _ j
      (not_initial_of_inhabited (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) y)
    have : IsIso ((Action.isContinuous FintypeCat G).ι.map j) := inferInstance
    rwa [ObjectProperty.ι_map, ObjectProperty.homMk_hom] at this

/-- `G` acts transitively on a connected finite continuous `G`-set. -/
theorem isPretransitive_of_isConnected (X : ContAction FintypeCat.{u} G) [IsConnected X] :
    MulAction.IsPretransitive G X.obj.V :=
  have := isConnected_obj X
  FintypeCat.Action.pretransitive_of_isConnected G X.obj

variable (G) in
/-- Finite continuous `G`-sets form an essentially small category. -/
instance instEssentiallySmallIsContinuous :
    ObjectProperty.EssentiallySmall.{u} (Action.isContinuous FintypeCat.{u} G) :=
  .of_le (Q := ⊤) le_top

/-- Every pair of points of finite continuous `G`-sets with the same image in `S` comes from a
point of the pullback. -/
theorem exists_fiberFunctor_pullback {S T₁ T₂ : ContAction FintypeCat.{u} G} (f₁ : T₁ ⟶ S)
    (f₂ : T₂ ⟶ S) (t₁ : (fiberFunctor G).obj T₁) (t₂ : (fiberFunctor G).obj T₂)
    (h : (fiberFunctor G).map f₁ t₁ = (fiberFunctor G).map f₂ t₂) :
    ∃ p : (fiberFunctor G).obj (pullback f₁ f₂),
      (fiberFunctor G).map (pullback.fst f₁ f₂) p = t₁ ∧
        (fiberFunctor G).map (pullback.snd f₁ f₂) p = t₂ :=
  ⟨(fiberPullbackEquiv (forget₂ _ FintypeCat.{u}) f₁ f₂).symm ⟨(t₁, t₂), h⟩,
    fiberPullbackEquiv_symm_fst_apply .., fiberPullbackEquiv_symm_snd_apply ..⟩

/-- Two `G`-maps out of the underlying set of a connected finite continuous `G`-set that agree at
one point are equal, since `G` acts transitively. -/
theorem mulActionHom_ext_of_isConnected {A : ContAction FintypeCat.{u} G} [IsConnected A]
    {Y : Type*} [MulAction G Y] {φ ψ : (fiberFunctor G).obj A →[G] Y}
    (a : (fiberFunctor G).obj A) (h : φ a = ψ a) : φ = ψ := by
  have : MulAction.IsPretransitive G ((fiberFunctor G).obj A) := isPretransitive_of_isConnected A
  ext b
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
  rw [map_smul, map_smul, h]

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- An element of a profinite group acting trivially on every finite continuous `G`-set is the
identity: otherwise it moves the base coset of an open normal subgroup avoiding it. -/
theorem eq_one_of_forall_smul_eq (g : G)
    (h : ∀ (X : ContAction FintypeCat.{u} G) (x : X.obj.V), g • x = x) : g = 1 := by
  by_contra hg
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g)) (Ne.symm hg)
  have : Fintype (G ⧸ H.toSubgroup) := Fintype.ofFinite _
  -- `G ⧸ H` is a finite continuous `G`-set, since the normal subgroup `H` acts trivially on it.
  have hX : Action.isContinuous FintypeCat G (G ⧸ₐ H.toSubgroup) :=
    Action.trivialOnSet_le_isContinuous H.toOpenSubgroup _ fun h hh => by
      ext x
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      -- The action of `h` on the finite `G`-set `G ⧸ₐ H` is left multiplication on cosets.
      change h • (a : G ⧸ H.toSubgroup) = (a : G ⧸ H.toSubgroup)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
      simpa [mul_assoc] using H.isNormal'.conj_mem _ (H.inv_mem hh) a⁻¹
  have h1 := h ⟨_, hX⟩ (1 : G ⧸ H.toSubgroup)
  -- The action on the underlying set of `⟨G ⧸ₐ H, hX⟩` is the action of `G` on cosets.
  change g • (1 : G ⧸ H.toSubgroup) = 1 at h1
  rw [← QuotientGroup.mk_one, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
    QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at h1
  exact hH h1 rfl

/-- **A profinite group is a fundamental group of the forgetful functor on its finite continuous
actions.** -/
instance instIsFundamentalGroup :
    IsFundamentalGroup (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) G where
  naturality g _ _ f x := ConcreteCategory.congr_hom (f.hom.comm g) x
  transitive_of_isGalois X _ := isPretransitive_of_isConnected X
  continuous_smul X := X.property
  non_trivial' g h := eq_one_of_forall_smul_eq g h

end ContAction
