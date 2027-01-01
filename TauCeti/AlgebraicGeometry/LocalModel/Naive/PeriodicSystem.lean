/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.PeriodicSystem
public import TauCeti.AlgebraicGeometry.LocalModel.Naive.Basic

/-!
# The naive local model of a periodic system

Let `(B, V, O_B, 𝓛)` be an EL datum over `O`, and let `P` be a periodic system of modules over an
`O`-algebra `R`, for instance the standard system `Λ ↦ R ⊗ Λ`. This file attaches to `P` the data in
coordinates (`TauCeti.AlgebraicGeometry.NaiveModelDatum`) from which the naive local model is built.

The choices are a finite family `Λ i` of lattices of `𝓛`, isomorphisms `c i` of the modules
`P.obj (Λ i)` with one module `M`, and a finite family `b k` of elements of `O_B`. The transitions
are *all* the maps of the system between the chosen lattices: one for every `g` in the normalizer
of `O_B` with `g Λ i ⊆ Λ j`. They comprise the inclusions of the chain and its periodicity
isomorphisms.

The affine points of the naive local model are then described without the coordinates `c i`
(`TauCeti.ELDatum.PeriodicSystem.naiveModelHomEquiv`): over `A`, they are the families of submodules
of the modules `A ⊗ P.obj (Λ i)` which are compatible with the maps of the system, stable under the
`b k`, and whose quotients are finite projective with the prescribed determinant polynomial.

In the definition of Rapoport and Zink the family is indexed by all the lattices of `𝓛`, and the
`b k` generate `O_B` as an `O`-module. The datum is meant for families `Λ i` which meet every orbit
of the normalizer on `𝓛`. That the points are in that case the families over all of `𝓛` is not
proved here.

## Main definitions

* `TauCeti.ELDatum.PeriodicSystem.naiveModelDatum`: the data in coordinates.
* `TauCeti.ELDatum.PeriodicSystem.IsNaivePoint`: the naive local model conditions on a family of
  submodules of the modules `A ⊗ P.obj (Λ i)`.
* `TauCeti.ELDatum.PeriodicSystem.naiveModelHomEquiv`: the affine points of the naive local model;
  `naiveModelHomEquiv_apply_of_comp` is the naturality.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.isPoint_naiveModelDatum_iff`: the conditions in coordinates are
  the conditions on the modules of the system.
* `TauCeti.ELDatum.PeriodicSystem.IsNaivePoint.map`: these conditions are stable under base change.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
-/

public section

universe u w

open CategoryTheory Module.Grassmannian TensorProduct _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Module.Grassmannian

namespace TauCeti.ELDatum.PeriodicSystem

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R] (P : PeriodicSystem.{u, w} D R)
  {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ} {κ : Type*}

/-- **The naive local model datum of a periodic system.** The lattices `Λ i` are the steps of the
chain, `c i` are coordinates on their modules, `b k` are the elements of `O_B` whose action is
recorded, `d` is the rank of the quotients and `p` the prescribed determinant polynomial. The
transitions from `Λ i` to `Λ j` are the maps of the system lying over all the elements `g` of the
normalizer of `O_B` with `g Λ i ⊆ Λ j`. There are no forms.

This is reducible, like `NaiveModelDatum.baseChange`, because `rank` occurs in the types of the
points. -/
noncomputable abbrev naiveModelDatum (Λ : Fin n → D.Lattice) (c : ∀ i, P.obj (Λ i) ≃ₗ[R] M)
    (b : κ → D.order) (d : ℕ) (p : MvPolynomial κ R) :
    NaiveModelDatum R M n κ
      {a : Fin n × Fin n × D.normalizer // a.2.2 • Λ a.1 ≤ Λ a.2.1} Empty where
  rank := d
  src a := a.val.1
  tgt a := a.val.2.1
  trans a :=
    (c a.val.2.1).toLinearMap ∘ₗ P.map a.val.2.2 a.property ∘ₗ (c a.val.1).symm.toLinearMap
  act i k := (c i).conj (P.action (Λ i) (b k))
  left := Empty.elim
  right := Empty.elim
  form b := b.elim
  detPoly := p

variable [Fintype κ] {A B' : Type u} [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B'] {d : ℕ}

/-- **The naive local model conditions**, for the lattices `Λ i`, the elements `b k` of `O_B` and
the polynomial `p`, on a family of submodules `N i` of the modules `A ⊗ P.obj (Λ i)` whose
quotients are finite projective of rank `d`. -/
structure IsNaivePoint (Λ : Fin n → D.Lattice) (b : κ → D.order) (p : MvPolynomial κ R)
    (N : ∀ i, G(d, A ⊗[R] P.obj (Λ i); A)) : Prop where
  /-- The family is compatible with the maps of the system. -/
  map_le {i j : Fin n} (g : D.normalizer) (h : g • Λ i ≤ Λ j) :
    (N i).toSubmodule.map ((P.map g h).baseChange A) ≤ (N j).toSubmodule
  /-- The submodules are stable under the elements `b k` of `O_B`. -/
  mem_invtSubmodule (i : Fin n) (k : κ) :
    (N i).toSubmodule ∈ Module.End.invtSubmodule ((P.action (Λ i) (b k)).baseChange A)
  /-- The determinant condition. -/
  quotientDetPoly_eq (i : Fin n) :
    quotientDetPoly (N i) (fun k ↦ P.action (Λ i) (b k)) (mem_invtSubmodule i) =
      p.map (algebraMap R A)

variable {P} in
/-- The naive local model conditions are stable under base change. -/
theorem IsNaivePoint.map {Λ : Fin n → D.Lattice} {b : κ → D.order} {p : MvPolynomial κ R}
    {N : ∀ i, G(d, A ⊗[R] P.obj (Λ i); A)} (hN : P.IsNaivePoint Λ b p N) (f : A →ₐ[R] B') :
    P.IsNaivePoint Λ b p fun i ↦ Module.Grassmannian.map f (N i) where
  map_le g h := by
    rw [← mapIncidenceLocus_eq_bot_iff, mapIncidenceLocus_map,
      (mapIncidenceLocus_eq_bot_iff ..).2 (hN.map_le g h), Ideal.map_bot]
  mem_invtSubmodule i k := mem_invtSubmodule_map (hN.mem_invtSubmodule i k) f
  quotientDetPoly_eq i := by
    rw [quotientDetPoly_map f (N i) _ (hN.mem_invtSubmodule i), hN.quotientDetPoly_eq,
      MvPolynomial.map_map, f.comp_algebraMap]

variable {P} {Λ : Fin n → D.Lattice} (c : ∀ i, P.obj (Λ i) ≃ₗ[R] M) {b : κ → D.order}
  {p : MvPolynomial κ R}

/-- **The conditions in coordinates.** A family of submodules of the modules `A ⊗ P.obj (Λ i)`
satisfies the naive local model conditions exactly when its transport along the coordinates `c i`
is a point for the datum `naiveModelDatum`. -/
theorem isPoint_naiveModelDatum_iff (N : ∀ i, G(d, A ⊗[R] P.obj (Λ i); A)) :
    (P.naiveModelDatum Λ c b d p).IsPoint
        (fun i ↦ ((c i).baseChange R A _ _).grassmannianCongr (N i)) ↔
      P.IsNaivePoint Λ b p N := by
  have hact (i : Fin n) (k : κ) (x) :
      (c i).conj (P.action (Λ i) (b k)) (c i x) = c i (P.action (Λ i) (b k) x) := by
    simp [LinearEquiv.conj_apply]
  have hstab (i : Fin n) (k : κ) := map_toSubmodule_grassmannianCongr_baseChange_le_iff
    (c i) (c i) (hact i k) (N i) (N i)
  have hmap (i j : Fin n) (g : D.normalizer) (h : g • Λ i ≤ Λ j) :=
    map_toSubmodule_grassmannianCongr_baseChange_le_iff (c i) (c j) (φ := P.map g h)
      (ψ := (c j).toLinearMap ∘ₗ P.map g h ∘ₗ (c i).symm.toLinearMap) (by simp) (N i) (N j)
  constructor
  · intro h
    have hN (i : Fin n) (k : κ) := (Module.End.mem_invtSubmodule_iff_map_le _).2
      ((hstab i k).1 ((Module.End.mem_invtSubmodule_iff_map_le _).1 (h.mem_invtSubmodule i k)))
    exact ⟨fun {i j} g hg ↦ (hmap i j g hg).1 (h.map_trans_le ⟨(i, j, g), hg⟩), hN, fun i ↦
      (quotientDetPoly_grassmannianCongr_baseChange (c i) (hact i) (N i) (hN i) _).symm.trans
        (h.quotientDetPoly_eq i)⟩
  · intro h
    exact ⟨fun a ↦ (hmap _ _ _ a.property).2 (h.map_le _ a.property), fun i k ↦
      (Module.End.mem_invtSubmodule_iff_map_le _).2
        ((hstab i k).2 ((Module.End.mem_invtSubmodule_iff_map_le _).1 (h.mem_invtSubmodule i k))),
      fun b ↦ b.elim, fun i ↦
      (quotientDetPoly_grassmannianCongr_baseChange (c i) (hact i) (N i) (h.mem_invtSubmodule i)
        _).trans (h.quotientDetPoly_eq i)⟩

/-- **The affine points of the naive local model of a periodic system**, without coordinates: over
an `R`-algebra `A` they are the families of submodules of the modules `A ⊗ P.obj (Λ i)` which
satisfy the naive local model conditions. -/
noncomputable def naiveModelHomEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
        (P.naiveModelDatum Λ c b d p).scheme) ≃
      {N : ∀ i, G(d, A ⊗[R] P.obj (Λ i); A) // P.IsNaivePoint Λ b p N} :=
  (NaiveModelDatum.homEquiv (D := P.naiveModelDatum Λ c b d p)).trans
    ((Equiv.piCongrRight fun i ↦ ((c i).baseChange R A _ _).grassmannianCongr).subtypeEquiv
      fun N ↦ (isPoint_naiveModelDatum_iff c N).symm).symm

/-- In the coordinates `c i`, the bijection `naiveModelHomEquiv` is `NaiveModelDatum.homEquiv`. -/
@[simp]
theorem grassmannianCongr_naiveModelHomEquiv
    (f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      (P.naiveModelDatum Λ c b d p).scheme) (i : Fin n) :
    ((c i).baseChange R A _ _).grassmannianCongr ((naiveModelHomEquiv c f).val i) =
      (NaiveModelDatum.homEquiv (D := P.naiveModelDatum Λ c b d p) f).val i := by
  obtain ⟨N, rfl⟩ := (naiveModelHomEquiv c).symm.surjective f
  simp only [naiveModelHomEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  -- What remains is the value of `Equiv.subtypeEquiv` (`Equiv.subtypeEquiv_apply`). It does not
  -- rewrite, since the rank of the datum is `d` only by definition.
  rfl

/-- In the coordinates `c i`, the point of the naive local model which `naiveModelHomEquiv` attaches
to a family `N` of submodules of the modules `A ⊗ P.obj (Λ i)` is the transport of `N`. -/
@[simp]
theorem homEquiv_naiveModelHomEquiv_symm
    (N : {N : ∀ i, G(d, A ⊗[R] P.obj (Λ i); A) // P.IsNaivePoint Λ b p N}) (i : Fin n) :
    (NaiveModelDatum.homEquiv (D := P.naiveModelDatum Λ c b d p)
        ((naiveModelHomEquiv c).symm N)).val i =
      ((c i).baseChange R A _ _).grassmannianCongr (N.val i) := by
  rw [← grassmannianCongr_naiveModelHomEquiv, Equiv.apply_symm_apply]

/-- **Naturality.** Precomposition by an affine algebra map base changes each of the submodules
which correspond to an affine point of the naive local model. -/
theorem naiveModelHomEquiv_apply_of_comp (f : A →ₐ[R] B')
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      (P.naiveModelDatum Λ c b d p).scheme)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B'))) ⟶
      (P.naiveModelDatum Λ c b d p).scheme)
    (h : Spec.map (CommRingCat.ofHom (f : A →+* B')) ≫ g.left = g'.left) (i : Fin n) :
    (naiveModelHomEquiv c g').val i =
      Module.Grassmannian.map f ((naiveModelHomEquiv c g).val i) := by
  apply ((c i).baseChange R B' _ _).grassmannianCongr.injective
  rw [← map_grassmannianCongr_baseChange, grassmannianCongr_naiveModelHomEquiv,
    grassmannianCongr_naiveModelHomEquiv, NaiveModelDatum.homEquiv_apply_of_comp f g g' h]

end TauCeti.ELDatum.PeriodicSystem
