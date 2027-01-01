/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.CategoryTheory.Action.TrivialOn.Basic
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.CategoryTheory.Preadditive.Telescope
public import TauCeti.RepresentationTheory.Smooth.UnitProOrder
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.CategoryTheory.Triangulated.Compact.Telescope
import TauCeti.RingTheory.Nilpotent.GeomSum

/-!
# Trivial actions, extensions and homotopy colimits

Let `M' ⟶ M ⟶ M''` be equivariant morphisms between objects of a preadditive category with an
action of `G`, exact in the middle. If `g` acts trivially on `M'` and on `M''`, then `g` acts on `M`
by a unipotent endomorphism: the square of `M.ρ g - 1` is zero. In general `M.ρ g` is not the
identity. It is the identity if a power `M.ρ g ^ n` is, for an integer `n` which is invertible in
the endomorphisms of `M`: if `x ^ 2 = 0`, then `(1 + x) ^ n = 1 + n x`.

Let the coefficient ring `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical, and let
`P` be a group whose pro-order is invertible in `R`. We say that `P` acts FG-continuously on `M`
through a homomorphism `φ : P →* G` if the map `x ↦ M.ρ (φ x)` to the endomorphisms of `M` is
FG-continuous: it takes values in a finitely generated `R`-submodule and is continuous for the
module topology of this submodule (`TauCeti.FGContinuous`). Then the above applies. So `P` acts
trivially on `M` if it acts trivially on `M'` and `M''` and FG-continuously on `M`. The same follows
for a compact homotopy colimit of stages which are successive extensions, if `P` acts
FG-continuously on each stage. For example `P` can be a pro-`p` group and `R` a finite algebra over
`ℤ_ℓ`, with `ℓ ≠ p`.

The hypothesis on the pro-order cannot be omitted. The cyclic group of order `ℓ` acts on `𝔽_ℓ²` by
unipotent matrices, and the action is trivial on an invariant line and on the quotient by it. The
same holds for the hypothesis that `R` is `I`-adic with `I` in the Jacobson radical: the pro-order
of `ℤ_ℓ` is invertible in `ℚ_ℓ`, and `ℤ_ℓ` acts FG-continuously on `ℚ_ℓ²` by unipotent matrices.

## Main results

* `Action.ρ_sub_one_sq_eq_zero`: an element which acts trivially on both ends of an extension acts
  unipotently on the middle.
* `Action.trivialOnSet_of_exact` and `Action.trivialOnSet_of_distTriang`: a set which acts trivially
  on both ends of an extension acts trivially on the middle, if each of its elements acts on the
  middle with a finite order dividing an integer which is invertible in the endomorphisms.
* `Action.trivialOnSet_of_distTriang_left` and `Action.trivialOnSet_of_distTriang_right`: the same
  for the first and the third object of a distinguished triangle, if the connecting morphism and
  the other morphism at this object are equivariant.
* `Action.exists_isUnit_ρ_pow_eq_one`: a group of invertible pro-order which acts FG-continuously,
  over a noetherian `I`-adic ring with `I` in the Jacobson radical, acts with such finite orders.
* `Action.trivialOnSet_range_of_distTriang`: triviality on the middle of a distinguished triangle
  for the image of a group of invertible pro-order which acts FG-continuously on the middle, over a
  noetherian `I`-adic ring with `I` in the Jacobson radical.
* `Action.trivialOnSet_of_telescope`: a compact homotopy colimit of objects with trivial action has
  trivial action.
* `Action.trivialOnSet_range_of_filtration`: a compact homotopy colimit has trivial action if the
  first stage and the successive cones have trivial action, for a group of invertible pro-order
  which acts FG-continuously on the stages, over a noetherian `I`-adic ring with `I` in the Jacobson
  radical.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section IX.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated TauCeti

namespace Action

variable {C : Type*} [Category* C] {G : Type*} [Monoid G] {S : Set G}

/-! ### Extensions -/

section Preadditive

variable [Preadditive C] {M' M M'' : Action C G}

/-- **An extension of trivial actions is unipotent.** Let `f : M' ⟶ M` and `q : M ⟶ M''` be
equivariant and exact in the middle, in the sense that each endomorphism of `M` which `q` kills
factors through `f`. If `g` acts trivially on `M'` and `M''`, then the square of `M.ρ g - 1` is
zero. -/
theorem ρ_sub_one_sq_eq_zero (f : M' ⟶ M) (q : M ⟶ M'')
    (hex : ∀ h : M.V ⟶ M.V, h ≫ q.hom = 0 → ∃ a, h = a ≫ f.hom) {g : G}
    (h' : M'.ρ g = 1) (h'' : M''.ρ g = 1) : (M.ρ g - 1) ^ 2 = 0 := by
  have hf : f.hom ≫ (M.ρ g - 1).asHom = 0 := by
    simp [Preadditive.comp_sub, ← f.comm, h']
  have hq : (M.ρ g - 1).asHom ≫ q.hom = 0 := by
    simp [Preadditive.sub_comp, q.comm, h'']
  obtain ⟨a, ha⟩ := hex _ hq
  ext
  rw [sq, End.mul_asHom]
  nth_rw 1 [ha]
  rw [Category.assoc, hf, comp_zero, End.zero_asHom]

/-- If `S` acts trivially on the two ends of an extension, and each element of `S` acts on the
middle with a finite order dividing an integer which is invertible in the endomorphisms, then `S`
acts trivially on the middle. -/
theorem trivialOnSet_of_exact (f : M' ⟶ M) (q : M ⟶ M'')
    (hex : ∀ h : M.V ⟶ M.V, h ≫ q.hom = 0 → ∃ a, h = a ≫ f.hom)
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End M.V) ∧ M.ρ g ^ n = 1)
    (h' : trivialOnSet C S M') (h'' : trivialOnSet C S M'') : trivialOnSet C S M :=
  trivialOnSet_iff.mpr fun g hg ↦ by
    obtain ⟨n, hn, hpow⟩ := hfin g hg
    exact IsNilpotent.eq_one_of_pow_eq_one ⟨2, ρ_sub_one_sq_eq_zero f q hex
      (trivialOnSet_iff.mp h' g hg) (trivialOnSet_iff.mp h'' g hg)⟩ hn hpow

/-- **FG-continuous actions have invertible finite orders.** Let `R` be a noetherian `I`-adic ring
with `I` in the Jacobson radical, and let `P` be a group whose pro-order is invertible in `R`. Let
`P` act on an object `M` of an `R`-linear category through `φ : P →* G`, such that the map
`x ↦ M.ρ (φ x)` to the `R`-module of endomorphisms of `M` is FG-continuous. Then each element of `P`
acts on `M` with a finite order dividing an integer which is invertible in the endomorphisms. -/
theorem exists_isUnit_ρ_pow_eq_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsNoetherianRing R] [Linear R C] {I : Ideal R} {P : Type*} [Group P] [TopologicalSpace P]
    {φ : P →* G} (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R) (hP : HasUnitProOrder R P)
    (hφ : FGContinuous R fun x ↦ M.ρ (φ x)) (x : P) :
    ∃ n : ℕ, IsUnit (n : End M.V) ∧ M.ρ (φ x) ^ n = 1 := by
  obtain ⟨n, hn, hpow⟩ :=
    (M.ρ.comp φ).exists_isUnit_pow_eq_one_of_fgContinuous hI hIj hP hφ x
  exact ⟨n, hn.natCast_of_algebra, hpow⟩

end Preadditive

section Pretriangulated

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {M' M M'' : Action C G}

/-- **Triviality on the middle of a distinguished triangle.** Let `M' ⟶ M ⟶ M''` be the first two
morphisms of a distinguished triangle. They are equivariant, and the third one is arbitrary. If `S`
acts trivially on `M'` and `M''`, and for each `g ∈ S` there is an integer `n`, invertible in the
endomorphisms of `M`, with `M.ρ g ^ n = 1`, then `S` acts trivially on `M`. -/
theorem trivialOnSet_of_distTriang (f : M' ⟶ M) (q : M ⟶ M'') {δ : M''.V ⟶ M'.V⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f.hom q.hom δ ∈ distTriang C)
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End M.V) ∧ M.ρ g ^ n = 1)
    (h' : trivialOnSet C S M') (h'' : trivialOnSet C S M'') : trivialOnSet C S M :=
  trivialOnSet_of_exact f q (Triangle.coyoneda_exact₂ _ hT) hfin h' h''

/-- **Triviality on the third object of a distinguished triangle.** Let the second and the third
morphism of the distinguished triangle `M' ⟶ M ⟶ M'' ⟶ M'⟦1⟧` be equivariant. If `S` acts trivially
on `M'` and `M`, and each element of `S` acts on `M''` with a finite order dividing an integer which
is invertible in the endomorphisms, then `S` acts trivially on `M''`. -/
theorem trivialOnSet_of_distTriang_right {f : M'.V ⟶ M.V} (q : M ⟶ M'')
    (δ : M'' ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj M')
    (hT : Triangle.mk f q.hom δ.hom ∈ distTriang C)
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End M''.V) ∧ M''.ρ g ^ n = 1)
    (h' : trivialOnSet C S M') (h : trivialOnSet C S M) : trivialOnSet C S M'' :=
  -- The object under the shift of `M'` is `M'.V⟦1⟧`, by `Functor.mapAction_obj_V`.
  trivialOnSet_of_distTriang q δ (rot_of_distTriang _ hT) hfin h (trivialOnSet_mapAction_obj _ h')

/-- **Triviality on the first object of a distinguished triangle.** Let the first and the third
morphism of the distinguished triangle `M' ⟶ M ⟶ M'' ⟶ M'⟦1⟧` be equivariant. If `S` acts trivially
on `M` and `M''`, and each element of `S` acts on `M'` with a finite order dividing an integer which
is invertible in the endomorphisms, then `S` acts trivially on `M'`. -/
theorem trivialOnSet_of_distTriang_left (f : M' ⟶ M) {q : M.V ⟶ M''.V}
    (δ : M'' ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj M')
    (hT : Triangle.mk f.hom q δ.hom ∈ distTriang C)
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End M'.V) ∧ M'.ρ g ^ n = 1)
    (h : trivialOnSet C S M) (h'' : trivialOnSet C S M'') : trivialOnSet C S M' :=
  -- After the shift, `M'` is the middle object of the triangle, rotated twice. The object and the
  -- morphism under the images of `M'` and `f` are `M'.V⟦1⟧` and `f.hom⟦1⟧'`, by definition of
  -- `Functor.mapAction`.
  (trivialOnSet_mapAction_obj_iff (shiftFunctor C (1 : ℤ))).mp <|
    trivialOnSet_of_exact δ (((shiftFunctor C (1 : ℤ)).mapAction G).map f)
      (Triangle.coyoneda_exact₁ _ hT)
      (fun g hg ↦ by
        obtain ⟨n, hn, hpow⟩ := hfin g hg
        let F := (shiftFunctor C (1 : ℤ)).mapEndRingHom M'.V
        have hρ : (((shiftFunctor C (1 : ℤ)).mapAction G).obj M').ρ g = F (M'.ρ g) := by
          ext
          rw [Functor.mapAction_obj_ρ_apply_asHom, Functor.mapEndRingHom_apply_asHom]
        exact ⟨n, map_natCast F n ▸ hn.map F, by rw [hρ, ← map_pow, hpow, map_one]⟩)
      h'' (trivialOnSet_mapAction_obj _ h)

/-- **A compact homotopy colimit of trivial actions is trivial.** Let `M` be a homotopy colimit of
the underlying objects of a sequential diagram `D` of objects with an action, such that the
morphisms `D.obj n ⟶ M` are equivariant. If `M` is compact and `S` acts trivially on each stage,
then `S` acts trivially on `M`. -/
theorem trivialOnSet_of_telescope {D : ℕ ⥤ Action C G} [HasCoproduct (D ⋙ forget C G).obj]
    (c : ∀ n, D.obj n ⟶ M) {δ : M.V ⟶ (∐ (D ⋙ forget C G).obj)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (D ⋙ forget C G).telescopeMap (Sigma.desc fun n ↦ (c n).hom) δ ∈ distTriang C)
    (hM : IsCompactForCoproducts M.V) (hD : ∀ n, trivialOnSet C S (D.obj n)) :
    trivialOnSet C S M := by
  obtain ⟨n, h, hn⟩ := hM.exists_eq_comp_telescope hT (𝟙 M.V)
  rw [Sigma.ι_comp_desc] at hn
  have : IsSplitEpi (c n).hom := ⟨⟨⟨h, hn.symm⟩⟩⟩
  exact trivialOnSet_of_epi (c n) (hD n)

/-! ### FG-continuous actions of groups of invertible pro-order -/

section Continuous

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsNoetherianRing R] [Linear R C]
  {I : Ideal R} {P : Type*} [Group P] [TopologicalSpace P] {φ : P →* G}

/-- Let `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical, and let `P` be a group
whose pro-order is invertible in `R`. If `P` acts trivially on the two ends of an extension and
FG-continuously on the middle, then it acts trivially on the middle. -/
theorem trivialOnSet_range_of_distTriang (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R)
    (hP : HasUnitProOrder R P) (f : M' ⟶ M) (q : M ⟶ M'') {δ : M''.V ⟶ M'.V⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f.hom q.hom δ ∈ distTriang C)
    (hφ : FGContinuous R fun x ↦ M.ρ (φ x))
    (h' : trivialOnSet C (Set.range φ) M') (h'' : trivialOnSet C (Set.range φ) M'') :
    trivialOnSet C (Set.range φ) M := by
  refine trivialOnSet_of_distTriang f q hT ?_ h' h''
  rintro _ ⟨x, rfl⟩
  exact exists_isUnit_ρ_pow_eq_one hI hIj hP hφ x

/-- Let `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical, and let `P` be a group
whose pro-order is invertible in `R`. Let `D` be a sequential diagram of objects on which `P` acts
FG-continuously. If `P` acts trivially on the first stage and on the cone `Q n` of each transition
morphism, then it acts trivially on each stage. -/
theorem trivialOnSet_range_obj_of_filtration (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R)
    (hP : HasUnitProOrder R P) {D : ℕ ⥤ Action C G} {Q : ℕ → Action C G}
    (q : ∀ n, D.obj (n + 1) ⟶ Q n) {δ : ∀ n, (Q n).V ⟶ (D.obj n).V⟦(1 : ℤ)⟧}
    (hT : ∀ n, Triangle.mk (D.map (homOfLE n.le_succ)).hom (q n).hom (δ n) ∈ distTriang C)
    (hφ : ∀ n, FGContinuous R fun x ↦ (D.obj n).ρ (φ x))
    (h₀ : trivialOnSet C (Set.range φ) (D.obj 0)) (hQ : ∀ n, trivialOnSet C (Set.range φ) (Q n))
    (n : ℕ) : trivialOnSet C (Set.range φ) (D.obj n) := by
  induction n with
  | zero => exact h₀
  | succ n ih => exact trivialOnSet_range_of_distTriang hI hIj hP _ (q n) (hT n) (hφ _) ih (hQ n)

/-- **Compact homotopy colimits.** Let `R` be a noetherian `I`-adic ring with `I` in the Jacobson
radical, and let `P` be a group whose pro-order is invertible in `R`. Let `M` be compact and a
homotopy colimit of a sequential diagram `D` of objects on which `P` acts FG-continuously, with
equivariant morphisms `D.obj n ⟶ M`. If `P` acts trivially on the first stage and on the cone `Q n`
of each transition morphism, then it acts trivially on `M`. -/
theorem trivialOnSet_range_of_filtration (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R)
    (hP : HasUnitProOrder R P) {D : ℕ ⥤ Action C G} [HasCoproduct (D ⋙ forget C G).obj]
    {Q : ℕ → Action C G} (q : ∀ n, D.obj (n + 1) ⟶ Q n)
    {δ : ∀ n, (Q n).V ⟶ (D.obj n).V⟦(1 : ℤ)⟧}
    (hT : ∀ n, Triangle.mk (D.map (homOfLE n.le_succ)).hom (q n).hom (δ n) ∈ distTriang C)
    (hφ : ∀ n, FGContinuous R fun x ↦ (D.obj n).ρ (φ x))
    (h₀ : trivialOnSet C (Set.range φ) (D.obj 0)) (hQ : ∀ n, trivialOnSet C (Set.range φ) (Q n))
    (c : ∀ n, D.obj n ⟶ M) {ε : M.V ⟶ (∐ (D ⋙ forget C G).obj)⟦(1 : ℤ)⟧}
    (hM : Triangle.mk (D ⋙ forget C G).telescopeMap (Sigma.desc fun n ↦ (c n).hom) ε ∈
      distTriang C) (hMc : IsCompactForCoproducts M.V) : trivialOnSet C (Set.range φ) M :=
  trivialOnSet_of_telescope c hM hMc
    (trivialOnSet_range_obj_of_filtration hI hIj hP q hT hφ h₀ hQ)

end Continuous

end Pretriangulated

end Action
