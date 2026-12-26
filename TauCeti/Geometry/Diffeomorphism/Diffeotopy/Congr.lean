/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Group

/-!
# Transporting diffeotopies along a diffeomorphism

A diffeomorphism `e : M ≃ₘ^n⟮J, J'⟯ N`, possibly between manifolds modelled on different model
vector spaces, conjugates a diffeotopy `φ_t` of `M` into the
diffeotopy `e ∘ φ_t ∘ e⁻¹` of `N` (`TauCeti.Diffeotopy.transDiffeomorph`). Conjugation commutes
with the pointwise product of diffeotopies (`TauCeti.Diffeotopy.transDiffeomorph_mul`), so it is a
group isomorphism `Diffeomorph.diffeotopyCongr e` between the groups of diffeotopies
(`TauCeti.Diffeotopy.instGroup`). Its time slices are the conjugated time slices: it intertwines
evaluation at each time with the conjugation isomorphism `Diffeomorph.diffCongr e` of the
self-diffeomorphism groups.

The case of interest is the identity of a manifold read in two atlases. For a manifold `M` charted
on `ℝⁿ⁺¹`, `TauCeti.HalfSpaceModel.diffeomorph n M ∞` is the identity of `M` from its atlas to the
half-space atlas, so `diffeotopyCongr` of it is a bijection between the diffeotopies of `M` for the
two atlases, under which corresponding diffeotopies move every point in the same way at every time.
In the converse direction, `TauCeti.BoundarylessModel.interiorDiffeomorph` compares a manifold
with corners and empty boundary with its vector-space atlas. Together with `Diffeomorph.diffCongr`
for the self-diffeomorphism groups, this lets smooth isotopies be moved freely between the two
models of a closed surface.

## Main definitions

* `Diffeomorph.diffeotopyCongr e`: the group isomorphism
  `TauCeti.Diffeotopy J n M ≃* TauCeti.Diffeotopy J' n N` conjugating by `e`.

## Main results

* `Diffeomorph.diffeotopyCongr_refl`, `Diffeomorph.diffeotopyCongr_trans` and
  `Diffeomorph.diffeotopyCongr_symm`: functoriality of the isomorphism.
* `Diffeomorph.timeSlice_diffeotopyCongr` and `Diffeomorph.final_diffeotopyCongr`: the time
  slices and the final diffeomorphism of the transported diffeotopy are the conjugates
  `Diffeomorph.diffCongr e (φ_t)`.
* `Diffeomorph.timeSliceHom_comp_diffeotopyCongr` and
  `Diffeomorph.finalHom_comp_diffeotopyCongr`: the same statements as commutative squares of group
  homomorphisms.
-/

public section

noncomputable section

open unitInterval TauCeti
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω}

namespace Diffeomorph

/-- **Transport of diffeotopies along a diffeomorphism.** Conjugation by a diffeomorphism
`e : M ≃ₘ^n⟮J, J'⟯ N`, `φ_t ↦ e ∘ φ_t ∘ e⁻¹`, is a group isomorphism between the groups of `C^n`
diffeotopies of `M` and of `N` under the pointwise product. In particular, the identity of a
manifold read in two atlases compares the diffeotopies for the two atlases. -/
def diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) : Diffeotopy J n M ≃* Diffeotopy J' n N where
  toFun Φ := Φ.transDiffeomorph e
  invFun Ψ := Ψ.transDiffeomorph e.symm
  left_inv Φ := Diffeotopy.ext fun _ ↦ by simp
  right_inv Ψ := Diffeotopy.ext fun _ ↦ by simp
  map_mul' := Diffeotopy.transDiffeomorph_mul e

/-- The isomorphism `diffeotopyCongr e` conjugates a diffeotopy by `e`. -/
@[simp]
theorem diffeotopyCongr_apply (e : M ≃ₘ^n⟮J, J'⟯ N) (Φ : Diffeotopy J n M) :
    diffeotopyCongr e Φ = Φ.transDiffeomorph e :=
  (rfl)

/-- The inverse of `diffeotopyCongr e` conjugates by `e.symm`. -/
@[simp]
theorem diffeotopyCongr_symm (e : M ≃ₘ^n⟮J, J'⟯ N) :
    (diffeotopyCongr e).symm = diffeotopyCongr e.symm :=
  (rfl)

/-- Conjugating diffeotopies by the identity diffeomorphism is the identity isomorphism. -/
@[simp]
theorem diffeotopyCongr_refl :
    diffeotopyCongr (Diffeomorph.refl J M n) = MulEquiv.refl (Diffeotopy J n M) := by
  ext Φ : 1
  simp

/-- Transport of diffeotopies is functorial: conjugating by a composite diffeomorphism is the
composite of the conjugating isomorphisms. -/
@[simp]
theorem diffeotopyCongr_trans (e : M ≃ₘ^n⟮J, J'⟯ N) (e' : N ≃ₘ^n⟮J', K⟯ P) :
    diffeotopyCongr (e.trans e') = (diffeotopyCongr e).trans (diffeotopyCongr e') := by
  ext Φ : 1
  simp

/-- **The transported diffeotopy has the conjugated time slices.** The time slice at `t` of
`diffeotopyCongr e Φ` is the conjugate `e ∘ φ_t ∘ e⁻¹` of the time slice of `Φ`. -/
theorem timeSlice_diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) (Φ : Diffeotopy J n M) (t : I) :
    (diffeotopyCongr e Φ).timeSlice t = diffCongr e (Φ.timeSlice t) :=
  (Φ.timeSlice_transDiffeomorph e t).trans (diffCongr_apply e _).symm

/-- The final diffeomorphism of `diffeotopyCongr e Φ` is the conjugate by `e` of the final
diffeomorphism of `Φ`. -/
theorem final_diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) (Φ : Diffeotopy J n M) :
    (diffeotopyCongr e Φ).final = diffCongr e Φ.final :=
  (Φ.final_transDiffeomorph e).trans (diffCongr_apply e _).symm

/-- Naturality of evaluation at a time: transporting diffeotopies along `e` and then evaluating at
`t` equals evaluating at `t` and then conjugating by `e`. -/
theorem timeSliceHom_comp_diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) (t : I) :
    (Diffeotopy.timeSliceHom J' n N t).comp (diffeotopyCongr e).toMonoidHom =
      (diffCongr e).toMonoidHom.comp (Diffeotopy.timeSliceHom J n M t) :=
  MonoidHom.ext fun Φ ↦ by simpa using timeSlice_diffeotopyCongr e Φ t

/-- Naturality of the final diffeomorphism: transporting diffeotopies along `e` and then taking the
final diffeomorphism equals taking the final diffeomorphism and then conjugating by `e`. -/
theorem finalHom_comp_diffeotopyCongr (e : M ≃ₘ^n⟮J, J'⟯ N) :
    (Diffeotopy.finalHom J' n N).comp (diffeotopyCongr e).toMonoidHom =
      (diffCongr e).toMonoidHom.comp (Diffeotopy.finalHom J n M) :=
  MonoidHom.ext fun Φ ↦ by simpa using final_diffeotopyCongr e Φ

end Diffeomorph
