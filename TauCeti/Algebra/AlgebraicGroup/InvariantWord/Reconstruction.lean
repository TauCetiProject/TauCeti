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
* `TauCeti.ConstantGroup.polystableClassEquivPseudocharacter`: for a finite group `Q`, they are the
  pseudocharacters for the group `Spec H ⋊ Q` with the projection `η`.

## Main results

* `TauCeti.InvariantWordAlgebra.IsClosedRepresentative.ofFreeGroup_comp`: the substitution of words
  in a closed representative.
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

/-- **Substitution of words in a closed representative.** Let `z` be a closed representative of `χ`
at `ε`. Let the part `z ∘ r` be a closed representative at `ε ∘ r`, and let each rational point that
fixes this part fix `z`. Then the values at `z` of words `T j` are a closed representative of `χ` at
the values of these words at `ε`, if the letters of the part `r` are among the words. -/
theorem IsClosedRepresentative.ofFreeGroup_comp {n m l : ℕ} {ε : Fin m → Γ}
    {z : Fin m → 𝐏[k, H].obj (.of k k)} (hz : IsClosedRepresentative φ hφ χ ε z)
    {r : Fin n → Fin m} (hr : IsClosedRepresentative φ hφ χ (ε ∘ r) (z ∘ r))
    (hstab : ∀ g : 𝐏[k, H].obj (.of k k),
      (∀ i, g * z (r i) * (φ (.of k k) (η (ε (r i))) g)⁻¹ = z (r i)) →
        ∀ j, g * z j * (φ (.of k k) (η (ε j)) g)⁻¹ = z j)
    {T : Fin l → FreeGroup (Fin m)} {s : Fin n → Fin l} (hs : T ∘ s = FreeGroup.of ∘ r) :
    IsClosedRepresentative φ hφ χ (FreeGroup.lift ε ∘ T)
      (CrossedCocycle.ofFreeGroup (α := (φ (.of k k)).comp (η.comp (FreeGroup.lift ε))) z ∘ T) := by
  let c : CrossedCocycle ((φ (.of k k)).comp (η.comp (FreeGroup.lift ε))) :=
    CrossedCocycle.ofFreeGroup z
  have hθ : (η.comp (FreeGroup.lift ε)).comp (FreeGroup.lift T) =
      η.comp (FreeGroup.lift (FreeGroup.lift ε ∘ T)) := FreeGroup.ext_hom _ _ fun i ↦ by simp
  refine (isClosedRepresentative_iff_hasClosedGaugeOrbit rfl).2 ⟨?_, fun f ↦ ?_⟩
  · have hr' := ((isClosedRepresentative_iff_hasClosedGaugeOrbit
      (θ := (η.comp (FreeGroup.lift ε)).comp (FreeGroup.lift (FreeGroup.of ∘ r)))
      (FreeGroup.ext_hom _ _ fun i ↦ by simp)).1 hr).1
    have h := HasClosedGaugeOrbit.comapOfEq_lift (c := c) (δ := FreeGroup.of ∘ r)
      (by
        rw [c.comap_eq_ofFreeGroup]
        simpa [c, Function.comp_def] using hr')
      (fun g hg ↦ CrossedCocycle.ext_freeGroup fun j ↦ by
        simpa [c] using hstab g (fun i ↦ by simpa [c] using hg i) j) hs hθ
    convert h using 1
    exact CrossedCocycle.ext_freeGroup fun i ↦ by simp [c]
  · have hlift : (fun j ↦ ⟨c (T j), η (FreeGroup.lift ε (T j))⟩ :
        Fin l → (points 𝐏[k, H] φ hφ).obj (.of k k)) =
        FreeGroup.lift (fun i ↦ ⟨z i, η (ε i)⟩) ∘ T := by
      rw [← CrossedCocycle.toSemidirectHom_ofFreeGroup (η := η.comp (FreeGroup.lift ε))
        (fun i ↦ ⟨z i, η (ε i)⟩) (by simp)]
      exact funext fun j ↦ SemidirectProduct.ext (by simp [c]) (by simp)
    rw [← ι_substitute, ← (isClosedRepresentative_iff.1 hz).2]
    exact (congrArg (f.val (.of k k)) hlift).trans (substitute_apply _ _ _ T f _ _).symm

/-- **Words in an extension of a closed representative.** Let `x` be a closed representative of `χ`
at `δ`, and let `(x, y)` be one at `(δ, ε)`. Let each rational point that fixes `x` fix `y`. Then
for each word `w` in the letters of `(δ, ε)`, the value of `w` at `(x, y)` extends `x` to a closed
representative of `χ` at `δ` and the value of `w` at `(δ, ε)`. -/
theorem IsClosedRepresentative.append_ofFreeGroup {n m : ℕ} {δ : Fin n → Γ} {ε : Fin m → Γ}
    {x : Fin n → 𝐏[k, H].obj (.of k k)} {y : Fin m → 𝐏[k, H].obj (.of k k)}
    (hx : IsClosedRepresentative φ hφ χ δ x)
    (hy : IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x y))
    (hstab : ∀ g : 𝐏[k, H].obj (.of k k),
      (∀ i, g * x i * (φ (.of k k) (η (δ i)) g)⁻¹ = x i) →
        ∀ j, g * y j * (φ (.of k k) (η (ε j)) g)⁻¹ = y j) (w : FreeGroup (Fin (n + m))) :
    IsClosedRepresentative φ hφ χ
      (Fin.append δ fun _ : Fin 1 ↦ FreeGroup.lift (Fin.append δ ε) w)
      (Fin.append x fun _ ↦ CrossedCocycle.ofFreeGroup
        (α := (φ (.of k k)).comp (η.comp (FreeGroup.lift (Fin.append δ ε))))
          (Fin.append x y) w) := by
  have hδε : Fin.append δ ε ∘ Fin.castAdd m = δ := funext (Fin.append_left δ ε)
  have hxy : Fin.append x y ∘ Fin.castAdd m = x := funext (Fin.append_left x y)
  have h := hy.ofFreeGroup_comp (r := Fin.castAdd m) (by rwa [hδε, hxy])
    (fun g hg ↦ Fin.addCases (by simpa using hg) (by simpa using hstab g (by simpa using hg)))
    (T := Fin.append (FreeGroup.of ∘ Fin.castAdd m) fun _ : Fin 1 ↦ w) (s := Fin.castAdd 1)
    (funext (Fin.append_left _ _))
  convert h using 1 <;> exact funext (Fin.addCases (by simp) (by simp))

/-- Let `x` be a closed representative of `χ` at `δ` that extends in exactly one way to each longer
tuple, and let each rational point that fixes `x` fix these extensions. Then the extensions of `x`
by one entry are a crossed cocycle, and its values at a tuple `ε` are the extension of `x` to
`(δ, ε)`. -/
private theorem exists_crossedCocycle_forall_apply_eq {n : ℕ} {δ : Fin n → Γ}
    {x : Fin n → 𝐏[k, H].obj (.of k k)} (hx : IsClosedRepresentative φ hφ χ δ x)
    (hu : ∀ (m : ℕ) (ε : Fin m → Γ),
      ∃! y, IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x y))
    (hstab : ∀ (m : ℕ) (ε : Fin m → Γ) (y : Fin m → 𝐏[k, H].obj (.of k k)),
      IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x y) →
        ∀ g : 𝐏[k, H].obj (.of k k),
          (∀ i, g * x i * (φ (.of k k) (η (δ i)) g)⁻¹ = x i) →
            ∀ j, g * y j * (φ (.of k k) (η (ε j)) g)⁻¹ = y j) :
    ∃ c : CrossedCocycle ((φ (.of k k)).comp η), (∀ i, c (δ i) = x i) ∧
      ∀ (m : ℕ) (ε : Fin m → Γ),
        IsClosedRepresentative φ hφ χ (Fin.append δ ε) (Fin.append x fun j ↦ c (ε j)) := by
  choose y hy hyu using hu
  -- The value at `γ` is the unique extension of `x` by one entry.
  let c₀ (γ : Γ) : 𝐏[k, H].obj (.of k k) := y 1 (fun _ ↦ γ) 0
  -- The values at words in `(δ, ε)` are the values of the cocycle of the free group.
  have key {m : ℕ} (ε : Fin m → Γ) (w : FreeGroup (Fin (n + m))) :
      c₀ (FreeGroup.lift (Fin.append δ ε) w) = CrossedCocycle.ofFreeGroup
        (α := (φ (.of k k)).comp (η.comp (FreeGroup.lift (Fin.append δ ε))))
        (Fin.append x (y m ε)) w :=
    (congrFun (hyu 1 _ _ (hx.append_ofFreeGroup (hy m ε) (hstab m ε _ (hy m ε)) w)) 0).symm
  have hcε {m : ℕ} (ε : Fin m → Γ) (j : Fin m) : c₀ (ε j) = y m ε j := by
    simpa using key ε (.of (Fin.natAdd n j))
  refine ⟨⟨c₀, fun γ γ' ↦ ?_⟩, fun i ↦ ?_, fun m ε ↦ ?_⟩
  · have h := key ![γ, γ'] (.of (Fin.natAdd n 0) * .of (Fin.natAdd n 1))
    rw [CrossedCocycle.apply_mul, CrossedCocycle.ofFreeGroup_of, CrossedCocycle.ofFreeGroup_of,
      Fin.append_right, Fin.append_right, ← hcε, ← hcε] at h
    simpa using h
  · have h := key Fin.elim0 (.of (Fin.castAdd 0 i))
    rwa [FreeGroup.lift_apply_of, CrossedCocycle.ofFreeGroup_of, Fin.append_left,
      Fin.append_left] at h
  · simpa only [CrossedCocycle.coe_mk, hcε] using hy m ε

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
  obtain ⟨n, δ, x, hx, hδ⟩ := χ.exists_forall_existsUnique_isClosedRepresentative_append hH
  obtain ⟨c, hcx, hc⟩ := exists_crossedCocycle_forall_apply_eq hx (fun m ε ↦ (hδ m ε).1)
    fun m ε ↦ (hδ m ε).2
  obtain rfl : (fun i ↦ c (δ i)) = x := funext hcx
  refine ⟨c, isPolystable_iff_exists_forall_smul_eq.2 ⟨n, δ, ?_, fun g hg ↦ ?_⟩, ?_⟩
  · rw [c.comap_eq_ofFreeGroup]
    simpa only [FreeGroup.lift_apply_of] using
      ((isClosedRepresentative_iff_hasClosedGaugeOrbit rfl).1 hx).1
  · exact CrossedCocycle.ext fun γ ↦ (CrossedCocycle.smul_apply g c γ).trans <|
      (hδ 1 fun _ ↦ γ).2 _ (hc 1 _) g (fun i ↦ (CrossedCocycle.smul_apply g c (δ i)).symm.trans
        (hg i)) 0
  · refine hom_ext fun {m} ε f ↦ ?_
    have h := (isClosedRepresentative_iff.1 (hc m ε)).2 (reindex _ φ hφ (Fin.natAdd n) f)
    have hε : Fin.append δ ε ∘ Fin.natAdd n = ε := funext (Fin.append_right δ ε)
    rw [ι_reindex, hε] at h
    rw [evalCocycle_ι, ← h]
    refine (congrArg (f.val (.of k k)) (funext fun j ↦ ?_)).trans
      (reindex_apply _ _ _ _ f _ _).symm
    exact SemidirectProduct.ext
      ((c.left_toSemidirectHom (ε j)).trans
        (Fin.append_right (fun i ↦ c (δ i)) (fun j ↦ c (ε j)) j).symm)
      ((c.right_toSemidirectHom (ε j)).trans (congrArg η (Fin.append_right δ ε j)).symm)

/-- **Uniqueness of the reconstruction.** Let `Spec H` be a geometrically reductive group of finite
type over an algebraically closed field. Two polystable crossed cocycles have the same evaluation on
the invariant word algebra if and only if they are gauge equivalent. -/
theorem _root_.TauCeti.crossedCocycleFunctor.IsPolystable.evalCocycle_eq_iff_exists_smul_eq
    (hH : Bialgebra.IsGeometricallyReductive k H) {c c' : CrossedCocycle ((φ (.of k k)).comp η)}
    (hc : IsPolystable φ hφ c) (hc' : IsPolystable φ hφ c') :
    evalCocycle (hφ := hφ) c = evalCocycle c' ↔ ∃ g : 𝐏[k, H].obj (.of k k), g • c = c' := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ (evalCocycle_smul g c).symm⟩
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨n, δ, hδ, hstab⟩ := isPolystable_iff_exists_forall_smul_eq.1 hc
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

/-- **Characters of the invariant word algebra are gauge classes of crossed cocycles.** Let
`Spec H` be a geometrically reductive group of finite type over an algebraically closed field `k`.
The class of a polystable crossed cocycle `c` corresponds to the evaluation at `c`. -/
noncomputable def polystableClassEquiv (hH : Bialgebra.IsGeometricallyReductive k H) :
    Quotient ((MulAction.orbitRel (𝐏[k, H].obj (.of k k))
      (CrossedCocycle ((φ (.of k k)).comp η))).comap
        (Subtype.val : {c // IsPolystable φ hφ c} → _)) ≃
      (InvariantWordAlgebra 𝐏[k, H] φ hφ η →ₐ[k] k) :=
  Setoid.surjectiveKerEqEquiv _ ⟨fun c ↦ evalCocycle c.val, fun χ ↦
      let ⟨c, hc, h⟩ := χ.exists_isPolystable_evalCocycle_eq hH
      ⟨⟨c, hc⟩, h⟩,
    Setoid.ext fun c c' ↦ by
      rw [Setoid.ker_def, eq_comm, c'.property.evalCocycle_eq_iff_exists_smul_eq hH c.property,
        Setoid.comap_rel, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]⟩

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

/-- **Reconstruction for pseudocharacters.** Let `Spec H` be a geometrically reductive group of
finite type over an algebraically closed field `k`, let a finite group `Q` act on it by `ρ`, and let
`J = Spec H ⋊ Q_k`. For a homomorphism `η : Γ →* Q`, the gauge classes of polystable crossed
cocycles of `Γ` with values in the rational points of `Spec H` are in bijection with the
pseudocharacters of `Γ` with values in `k`, for conjugation by the normal factor `Spec H` of `J`,
that have the projection `η`. -/
noncomputable def polystableClassEquivPseudocharacter
    (hH : Bialgebra.IsGeometricallyReductive k H) :
    Quotient ((MulAction.orbitRel (WithConv (H →ₐ[k] k))
      (CrossedCocycle ((pointsAction ρ k).comp η))).comap (Subtype.val :
        {c // IsPolystable (pointsFunctorAction ρ) (map_pointsFunctorAction ρ) (q := η) c} → _)) ≃
      {Θ : RelativePseudocharacter (action ρ).coordinateInl.hom Γ k //
        Θ.HasProjection (action ρ).coordinateInl_coordinateRightHom η} :=
  (polystableClassEquiv (φ := pointsFunctorAction ρ) (hφ := map_pointsFunctorAction ρ) hH).trans
    (ExcursionFamily.homEquiv.trans excursionFamilyEquiv)

/-- The bijection sends the class of `c` to the pseudocharacter of the homomorphism
`γ ↦ (c γ, η γ)` to the points of `Spec H ⋊ Q_k`. -/
@[simp]
theorem coe_polystableClassEquivPseudocharacter_mk (hH : Bialgebra.IsGeometricallyReductive k H)
    (c : {c : CrossedCocycle ((pointsAction ρ k).comp η) //
      IsPolystable (pointsFunctorAction ρ) (map_pointsFunctorAction ρ) (q := η) c}) :
    (polystableClassEquivPseudocharacter hH (Quotient.mk _ c)).val =
      RelativePseudocharacter.ofHom (action ρ).coordinateInl.hom
        ((semidirectPoint ρ k).comp c.val.toSemidirectHom) := by
  refine Eq.trans ?_ (coe_excursionFamilyEquiv_ofCocycle (A := .of k k) c.val)
  refine congrArg (fun Θ ↦ (excursionFamilyEquiv Θ).val) ?_
  have h := ExcursionFamily.homEquiv_symm_ofCocycle (R := .of k k)
    (hφ := map_pointsFunctorAction ρ) c.val
  have h' := polystableClassEquiv_mk (φ := pointsFunctorAction ρ)
    (hφ := map_pointsFunctorAction ρ) hH c
  exact (congrArg ExcursionFamily.homEquiv (h'.trans h.symm)).trans (Equiv.apply_symm_apply _ _)

end TauCeti.ConstantGroup
