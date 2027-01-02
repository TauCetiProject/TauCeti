/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ClosedRepresentative
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ProjectedPseudocharacter
public import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.Polystable
import TauCeti.Data.Setoid.Basic

/-!
# Reconstruction of crossed cocycles from their invariants

Let `G = Spec H` be a geometrically reductive group of finite type over an algebraically closed
field `k`, with an action of a group `Q`, and let `η : Γ →* Q` be a homomorphism of groups. A
crossed cocycle `c : Γ → G(k)` gives a character of the algebra `TauCeti.InvariantWordAlgebra`: the
values at `c` of the functions on tuples in `G ⋊ Q` that are invariant under conjugation by `G`.
This file proves that each character of this algebra comes from a crossed cocycle, and that this
crossed cocycle is unique up to gauge transformations if it is polystable
(`TauCeti.crossedCocycleFunctor.IsPolystable`), that is, if its values have closed orbits on large
tuples. No condition on the group `Γ`, on the characteristic of `k` or on the component group of `G`
is necessary.

## Outline of the proof

Let `χ` be a character. There are a tuple `δ` in `Γ` and a closed representative `x` of `χ` at `δ`
that extends in exactly one way to a closed representative `(x, y)` at `(δ, ε)`, for each tuple `ε`,
and each rational point that fixes `x` fixes `y`. Let `c γ` be the extension at the tuple with the
one entry `γ`. Let `w` be a word in the letters of `(δ, ε)`. The value of `w` at `(x, y)` extends
`x` to a closed representative at `δ` and the value of `w` at `(δ, ε)`: the invariant functions have
the correct values because one can substitute words in them, and the orbit is closed by the
condition on the rational points that fix `x`. So by uniqueness this value is the value of `c` at
the element `w` of `Γ`. The word `w = ε₀ ε₁` shows that `c` is a crossed cocycle, and the words with
one letter show that `c ∘ ε = y`, so `χ` is the evaluation at `c`.

Two polystable crossed cocycles with the same evaluation are gauge equivalent at each tuple, because
closed representatives are conjugate. By the Noetherian property they are gauge equivalent.

## Main definitions

* `TauCeti.InvariantWordAlgebra.polystableClassEquiv`: the gauge classes of polystable crossed
  cocycles are the characters of the invariant word algebra.
* `TauCeti.ConstantGroup.polystableClassEquivRelativePseudocharacter`: for a finite group `Q`, they
  are the relative pseudocharacters of `Γ` for conjugation by the normal factor `Spec H` of
  `Spec H ⋊ Q` that have the projection `η`.

## Main results

* `TauCeti.InvariantWordAlgebra.exists_isPolystable_evalCocycle_eq_of_forall_existsUnique`:
  a tuple that extends in exactly one way to a closed representative at each longer tuple gives a
  polystable crossed cocycle with the evaluation `χ`.
* `AlgHom.exists_isPolystable_evalCocycle_eq`: each character is the evaluation at a polystable
  crossed cocycle.
* `TauCeti.crossedCocycleFunctor.IsPolystable.evalCocycle_eq_iff_exists_smul_eq`: two polystable
  crossed cocycles have the same evaluation if and only if they are gauge equivalent.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*, arXiv:2310.14886, Theorem 3.7. This is the
  source of the definition of the crossed cocycle by extensions with one entry.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Theorem 4.5.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Proposition 11.7.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition VIII.3.8.
-/

public section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.ComoduleAlgebra WithConv
open TauCeti.crossedCocycleFunctor

universe u v w

namespace TauCeti.InvariantWordAlgebra

/-- The functor of points of `Spec H`. -/
local notation "𝐏[" K ", " C "]" => HopfAlgebra.pointsFunctor (R := K) (H := C)

section Field

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Group Q]
  {φ : ∀ R : CommAlgCat.{u} k, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (x : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q x) = φ T q (𝐏[k, H].map f x)}
  {Γ : Type w} [Group Γ] {η : Γ →* Q} {χ : InvariantWordAlgebra 𝐏[k, H] φ hφ η →ₐ[k] k}

/-- Let `Spec H` be of finite type over an algebraically closed field `k`. Let `x` be a tuple that
extends in exactly one way to a closed representative of `χ` at `(δ, ε)`, for each tuple `ε`. Then
the extensions of `x` by one entry are a crossed cocycle, and its values at a tuple `ε` are the
extension of `x` to `(δ, ε)`. -/
private theorem exists_crossedCocycle_forall_apply_eq {n : ℕ} {δ : Fin n → Γ}
    {x : Fin n → 𝐏[k, H].obj (.of k k)}
    (hu : ∀ (m : ℕ) (ε : Fin m → Γ),
      ∃! y, IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x y)) :
    ∃ c : CrossedCocycle ((φ (.of k k)).comp η), (∀ i, c (δ i) = x i) ∧
      ∀ (m : ℕ) (ε : Fin m → Γ),
        IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x fun j ↦ c (ε j)) := by
  -- The extension by the empty tuple is `x` itself.
  have hx : IsClosedRepresentative φ hφ χ δ x := by
    obtain ⟨y, hy, -⟩ := hu 0 Fin.elim0
    simpa [Subsingleton.elim y Fin.elim0, Fin.append_elim0] using hy
  choose y hy hyu using hu
  -- A rational point that fixes `x` moves an extension of `x` to an extension of `x`.
  have hstab {m : ℕ} (ε : Fin m → Γ) (g : 𝐏[k, H].obj (.of k k))
      (hg : ∀ i, g * x i * (φ (.of k k) (η (δ i)) g)⁻¹ = x i) (j : Fin m) :
      g * y m ε j * (φ (.of k k) (η (ε j)) g)⁻¹ = y m ε j := by
    refine congrFun (hyu m ε (fun j ↦ g * y m ε j * (φ (.of k k) (η (ε j)) g)⁻¹) ?_) j
    convert (WithConv.isClosedRepresentative_conj_iff g).2 (hy m ε) using 1
    exact funext (Fin.addCases (by simp [hg]) (by simp))
  -- The value at `γ` is the unique extension of `x` by one entry.
  let c₀ (γ : Γ) : 𝐏[k, H].obj (.of k k) := y 1 (fun _ ↦ γ) 0
  -- The values at words in `(δ, ε)` are the values of the cocycle of the free group.
  have key {m : ℕ} (ε : Fin m → Γ) (w : FreeGroup (Fin (n + m))) :
      c₀ (FreeGroup.lift (Fin.append δ ε) w) = CrossedCocycle.ofFreeGroup
        (α := (φ (.of k k)).comp (η.comp (FreeGroup.lift (Fin.append δ ε))))
        (Fin.append x (y m ε)) w :=
    (congrFun (hyu 1 _ _ (isClosedRepresentative_append_ofFreeGroup
      (isClosedRepresentative_iff.1 (hy m ε)).2
      ((isClosedRepresentative_iff_hasClosedGaugeOrbit_and_forall_eval_eq rfl).1 hx).1
        (hstab ε) w)) 0).symm
  have hcε {m : ℕ} (ε : Fin m → Γ) (j : Fin m) : c₀ (ε j) = y m ε j := by
    simpa using key ε (.of (Fin.natAdd n j))
  refine ⟨⟨c₀, fun γ γ' ↦ ?_⟩, fun i ↦ ?_, fun m ε ↦ ?_⟩
  · have h := key ![γ, γ'] (.of (Fin.natAdd n 0) * .of (Fin.natAdd n 1))
    simpa [CrossedCocycle.apply_mul, ← hcε] using h
  · simpa only [CrossedCocycle.coe_mk, FreeGroup.lift_apply_of, CrossedCocycle.ofFreeGroup_of,
      Fin.append_left] using key Fin.elim0 (.of (Fin.castAdd 0 i))
  · simpa only [CrossedCocycle.coe_mk, hcε] using hy m ε

/-- **Reconstruction from an extremal tuple.** Let `Spec H` be of finite type over an algebraically
closed field `k`. Let `δ` be a tuple in `Γ`, and let `x` be a tuple of rational points that extends
in exactly one way to a closed representative of `χ` at `(δ, ε)`, for each tuple `ε`. For the empty
tuple `ε` this says that `x` is a closed representative at `δ`. Then `χ` is the evaluation at a
polystable crossed cocycle `c` that has the values `x` at `δ`, and the values of `c` at `ε` are the
extension of `x`. Here `Spec H` does not have to be geometrically reductive. For a geometrically
reductive group such a tuple exists, by
`AlgHom.exists_forall_existsUnique_isClosedRepresentative_append`. -/
theorem exists_isPolystable_evalCocycle_eq_of_forall_existsUnique {n : ℕ} {δ : Fin n → Γ}
    {x : Fin n → 𝐏[k, H].obj (.of k k)}
    (hu : ∀ (m : ℕ) (ε : Fin m → Γ),
      ∃! y, IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x y)) :
    ∃ c : CrossedCocycle ((φ (.of k k)).comp η), IsPolystable φ hφ c ∧
      evalCocycle (hφ := hφ) c = χ ∧ (∀ i, c (δ i) = x i) ∧
        ∀ (m : ℕ) (ε : Fin m → Γ),
          IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x fun j ↦ c (ε j)) := by
  obtain ⟨c, hcx, hc⟩ := exists_crossedCocycle_forall_apply_eq hu
  have hχ : evalCocycle (hφ := hφ) c = χ := hom_ext fun {m} ε f ↦ by
    have h := (isClosedRepresentative_iff.1 (hc m ε)).2 (reindex _ φ hφ (Fin.natAdd n) f)
    have hε : Fin.append δ ε ∘ Fin.natAdd n = ε := funext (Fin.append_right δ ε)
    rw [ι_reindex, hε] at h
    rw [evalCocycle_ι, ← h]
    refine (congrArg (f.val (.of k k)) (funext fun j ↦ ?_)).trans
      (reindex_apply _ _ _ _ f _ _).symm
    exact SemidirectProduct.ext
      ((c.left_toSemidirectHom (ε j)).trans (Fin.append_right x (fun j ↦ c (ε j)) j).symm)
      ((c.right_toSemidirectHom (ε j)).trans (congrArg η (Fin.append_right δ ε j)).symm)
  refine ⟨c, isPolystable_iff.2 fun m ε ↦ ⟨n + m, Fin.append δ ε, Fin.natAdd n,
    funext (Fin.append_right δ ε), isClosedRepresentative_evalCocycle_iff.1 ?_⟩, hχ, hcx, hc⟩
  rw [hχ]
  convert hc m ε using 1
  exact funext (Fin.addCases (by simp [hcx]) (by simp))

variable (χ) in
/-- **Reconstruction of a crossed cocycle from its invariants.** Let `Spec H` be a geometrically
reductive group of finite type over an algebraically closed field `k`, with an action of a group
`Q`, and let `η : Γ →* Q` be a homomorphism. Each character of the invariant word algebra is the
evaluation at a polystable crossed cocycle of `Γ` with values in the rational points of `Spec H`. By
`IsPolystable.evalCocycle_eq_iff_exists_smul_eq`, this crossed cocycle is unique up to gauge
transformations. -/
theorem _root_.AlgHom.exists_isPolystable_evalCocycle_eq
    (hH : Bialgebra.IsGeometricallyReductive k H) :
    ∃ c : CrossedCocycle ((φ (.of k k)).comp η), IsPolystable φ hφ c ∧
      evalCocycle (hφ := hφ) c = χ := by
  obtain ⟨n, δ, x, -, hδ⟩ := χ.exists_forall_existsUnique_isClosedRepresentative_append hH
  obtain ⟨c, hc, hχ, -⟩ :=
    exists_isPolystable_evalCocycle_eq_of_forall_existsUnique fun m ε ↦ (hδ m ε).1
  exact ⟨c, hc, hχ⟩

/-- **Uniqueness of the reconstruction.** Let `Spec H` be a geometrically reductive group of finite
type over an algebraically closed field. Two polystable crossed cocycles have the same evaluation on
the invariant word algebra if and only if they are gauge equivalent. -/
theorem _root_.TauCeti.crossedCocycleFunctor.IsPolystable.evalCocycle_eq_iff_exists_smul_eq
    (hH : Bialgebra.IsGeometricallyReductive k H) {c c' : CrossedCocycle ((φ (.of k k)).comp η)}
    (hc : IsPolystable φ hφ c) (hc' : IsPolystable φ hφ c') :
    evalCocycle (hφ := hφ) c = evalCocycle c' ↔ ∃ g : 𝐏[k, H].obj (.of k k), g • c = c' := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ (evalCocycle_smul g c).symm⟩
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨n, δ, hδ, hstab⟩ :=
    isPolystable_iff_exists_hasClosedGaugeOrbit_and_forall_smul_eq.1 hc
  refine (exists_smul_eq_iff_forall_exists_smul_apply_eq (φ := fun R ↦ (φ R).comp η)
    (hφ := fun _ _ f γ x ↦ hφ f (η γ) x)).2 fun m κ ↦ ?_
  -- The tuple `κ` is a part of a tuple at which both crossed cocycles have a closed orbit.
  obtain ⟨l, ε, t, ht, hε'⟩ := isPolystable_iff.1 hc' (n + m) (Fin.append δ κ)
  have hε := hδ.comapOfEq_lift hstab (ε := ε) (t := t ∘ Fin.castAdd m)
    (by rw [← Function.comp_assoc, ht]; exact funext (Fin.append_left δ κ)) rfl
  rw [CrossedCocycle.comapOfEq_rfl, ← isClosedRepresentative_evalCocycle_iff] at hε
  rw [← isClosedRepresentative_evalCocycle_iff, ← h] at hε'
  obtain ⟨g, hg⟩ := hε.exists_eq_mul_mul_inv hH hε'
  refine ⟨g, fun i ↦ ?_⟩
  have hi : ε (t (Fin.natAdd n i)) = κ i :=
    (congrFun ht (Fin.natAdd n i)).trans (Fin.append_right δ κ i)
  rw [← hi, hg]
  exact CrossedCocycle.smul_apply g c _

/-- **Characters of the invariant word algebra are gauge classes of polystable crossed cocycles.**
Let `Spec H` be a geometrically reductive group of finite type over an algebraically closed field
`k`. The class of a polystable crossed cocycle `c` corresponds to the evaluation at `c`. -/
noncomputable def polystableClassEquiv (hH : Bialgebra.IsGeometricallyReductive k H) :
    Quotient ((MulAction.orbitRel (𝐏[k, H].obj (.of k k))
      (CrossedCocycle ((φ (.of k k)).comp η))).comap
        (Subtype.val : {c // IsPolystable φ hφ c} → _)) ≃
      (InvariantWordAlgebra 𝐏[k, H] φ hφ η →ₐ[k] k) :=
  Setoid.surjectiveKerEqEquiv _ ⟨fun c ↦ evalCocycle c.val, fun χ ↦
      let ⟨c, hc, h⟩ := χ.exists_isPolystable_evalCocycle_eq hH
      ⟨⟨c, hc⟩, h⟩,
    Setoid.ext fun c c' ↦ by
      rw [Setoid.ker_def, Setoid.comap_rel, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact eq_comm.trans (c'.property.evalCocycle_eq_iff_exists_smul_eq hH c.property)⟩

/-- The bijection sends the class of `c` to the evaluation at `c`. -/
@[simp]
theorem polystableClassEquiv_mk (hH : Bialgebra.IsGeometricallyReductive k H)
    (c : {c : CrossedCocycle ((φ (.of k k)).comp η) // IsPolystable φ hφ c}) :
    polystableClassEquiv hH (Quotient.mk _ c) = evalCocycle c.val :=
  Setoid.surjectiveKerEqEquiv_apply_mk ..

end Field

end TauCeti.InvariantWordAlgebra

/-! ### Pseudocharacters with prescribed projection -/

namespace TauCeti.ConstantGroup

open TauCeti.CommHopfAlgCat InvariantWordAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {Q : Type u} [Finite Q] [Group Q] [DecidableEq Q]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {ρ : Q →* Aut H}
  {Γ : Type w} [Group Γ] {η : Γ →* Q}

/-- **Reconstruction for relative pseudocharacters.** Let `Spec H` be a geometrically reductive
group of finite type over an algebraically closed field `k`, let a finite group `Q` act on it by
`ρ`, and let `J = Spec H ⋊ Q_k`. For a homomorphism `η : Γ →* Q`, the gauge classes of polystable
crossed cocycles of `Γ` with values in the rational points of `Spec H` are in bijection with the
relative pseudocharacters of `Γ` with values in `k`, for conjugation by the normal factor `Spec H`
of `J`, that have the projection `η`. -/
noncomputable def polystableClassEquivRelativePseudocharacter
    (hH : Bialgebra.IsGeometricallyReductive k H) :
    Quotient ((MulAction.orbitRel (WithConv (H →ₐ[k] k))
      (CrossedCocycle ((pointsAction ρ k).comp η))).comap (Subtype.val :
        {c // IsPolystable (pointsFunctorAction ρ) (map_pointsFunctorAction ρ) (q := η) c} → _)) ≃
      {Θ : RelativePseudocharacter (action ρ).coordinateInl.hom Γ k //
        Θ.HasProjection (action ρ).coordinateInl_coordinateRightHom η} :=
  (polystableClassEquiv (φ := pointsFunctorAction ρ) (hφ := map_pointsFunctorAction ρ) hH).trans
    (ExcursionFamily.homEquiv.trans excursionFamilyEquiv)

/-- The bijection sends the class of `c` to the relative pseudocharacter of the homomorphism
`γ ↦ (c γ, η γ)` to the points of `Spec H ⋊ Q_k`. -/
@[simp]
theorem coe_polystableClassEquivRelativePseudocharacter_mk
    (hH : Bialgebra.IsGeometricallyReductive k H)
    (c : {c : CrossedCocycle ((pointsAction ρ k).comp η) //
      IsPolystable (pointsFunctorAction ρ) (map_pointsFunctorAction ρ) (q := η) c}) :
    (polystableClassEquivRelativePseudocharacter hH (Quotient.mk _ c)).val =
      RelativePseudocharacter.ofHom (action ρ).coordinateInl.hom
        ((semidirectPoint ρ k).comp c.val.toSemidirectHom) := by
  have h := ExcursionFamily.homEquiv_symm_ofCocycle (R := .of k k)
    (hφ := map_pointsFunctorAction ρ) c.val
  have h' := polystableClassEquiv_mk (φ := pointsFunctorAction ρ)
    (hφ := map_pointsFunctorAction ρ) hH c
  -- The statement uses `pointsAction ρ k`, which is `pointsFunctorAction ρ (.of k k)` by
  -- definition. This blocks `rw`, so the next steps unfold
  -- `polystableClassEquivRelativePseudocharacter` as a composite (`Equiv.trans_apply`) of
  -- `polystableClassEquiv`, `ExcursionFamily.homEquiv` and `excursionFamilyEquiv`.
  refine Eq.trans ?_ (coe_excursionFamilyEquiv_ofCocycle (A := .of k k) c.val)
  refine congrArg (fun Θ ↦ (excursionFamilyEquiv Θ).val) ?_
  exact (congrArg ExcursionFamily.homEquiv (h'.trans h.symm)).trans (Equiv.apply_symm_apply _ _)

end TauCeti.ConstantGroup
